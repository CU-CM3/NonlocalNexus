import { researchFile } from './research.js';

// A check is deliberately pinned to one mathematical record and edition.
// A later version or a different experiment requires its own registration.
export const studyFile = 'data/replications.json';
export const studyUrl = './' + studyFile;
export let studies = Object.create( null );

// The Figure 4 study was checked against the July 12 manuscript. Only the
// July 25 theory manuscript has a PDF digest. Never transfer it to this study.
const figure4 = {
    id: 'N12-result-5@1',
    fingerprint: 'e7ad15a4ae68527e2f60e6c6b50b785943f7cf78d5ff07038023499c9e6a8a45',
    edition: 'Accepted manuscript, 12 July 2016',
    url: 'https://www.sciencedirect.com/science/article/am/pii/S0045782516308210?via%3Dihub=',
    locator: '§4.1, Figure 4, manuscript pp. 17–18',
};

const isDigest = ( value ) => typeof value === 'string' && /^[0-9a-f]{64}$/.test( value );

function validPaper( id, entry ) {
    if ( id !== figure4.id ) return isDigest( entry.paperSha256 );
    return (
        entry.grade === 'some' &&
        entry.paperSha256 === null &&
        entry.fingerprint === figure4.fingerprint
    );
}

export function registerStudies( registry ) {
    for ( const [ id, entry ] of Object.entries( registry ) ) {
        if (
            ![ 'run', 'some' ].includes( entry?.grade ) ||
            !isDigest( entry.fingerprint ) ||
            !validPaper( id, entry ) ||
            ![ entry.summary, entry.scope, entry.alternative ].every(
                ( value ) => typeof value === 'string' && value.trim(),
            )
        )
            throw new Error( 'Invalid numerical registration' );
    }
    studies = Object.freeze( Object.assign( Object.create( null ), registry ) );
}

export function studyCommand( id ) {
    return 'node reproduce.mjs ' + id;
}

export function recordedStudy( record ) {
    const id = record?.claimId;
    if ( !Object.hasOwn( studies, id ) ) return null;
    const s = studies[ id ];
    return record.id === 'replay-' + id &&
        record.kind === 'numerical' &&
        record.status === 'passed' &&
        record.widget === 'numerical-replay' &&
        record.url === studyUrl &&
        record.scope === s.scope &&
        record.summary === s.summary &&
        record.command === studyCommand( id ) &&
        /^[a-f0-9]{64}$/.test( record.artifactSha256 )
        ? s
        : null;
}

export function isStudyRecord( record ) {
    return (
        record.widget === 'numerical-replay' ||
        record.url === studyUrl ||
        record.id?.startsWith( 'replay-' )
    );
}

// Retain exactly the verified bytes for the lifetime of this release.
// A download must not refetch a different file with the same URL.
const archives = new Map();
function retain( path, bytes ) {
    const link = URL.createObjectURL( new Blob( [ bytes ], { type: 'application/json' } ) );
    if ( archives.has( path ) ) URL.revokeObjectURL( archives.get( path ) );
    archives.set( path, link );
}
export function archiveHref( path ) {
    return archives.get( path ) || '';
}

export const interiorId = 'N3-interior-demo@1';
export const interiorUrl = './data/experiment.json';
export function isInteriorRecord( e ) {
    return (
        e.id === 'evidence-N3-interior' || e.url === interiorUrl || e.widget === 'interior-midpoint'
    );
}

export async function checkInterior( atlas, matchesDigest ) {
    const results = atlas.evidence.filter( isInteriorRecord );
    const c = atlas.claims.find( ( claim ) => claim.id === interiorId );
    if ( !results.length && !c ) return true;
    const [ r ] = results;
    if (
        results.length !== 1 ||
        r.id !== 'evidence-N3-interior' ||
        r.claimId !== interiorId ||
        r.kind !== 'numerical' ||
        r.widget !== 'interior-midpoint' ||
        r.url !== interiorUrl ||
        r.status !== 'passed' ||
        c?.extractionStatus !== 'derived_example' ||
        c.section !== 'numerical'
    )
        return false;
    const response = await researchFile( interiorUrl );
    const bytes = await response.arrayBuffer();
    if ( !( await matchesDigest( bytes, r.artifactSha256 ) ) ) return false;
    const run = JSON.parse( new TextDecoder().decode( bytes ) );
    if (
        run.experiment !== 'N3 interior constant-kernel operator' ||
        run.source !== c.sourceUrl ||
        !run.corrected ||
        !run.uncorrected
    )
        return false;
    retain( interiorUrl, bytes );
    return true;
}

// Verify a release as a unit, including the offline program, before it can
// supply a blue mark. An unavailable replay does not hide unrelated proofs.
export async function readStudies( atlas, matchesDigest ) {
    const records = atlas.evidence.filter( isStudyRecord );
    if ( !records.length ) return null;
    const digest = records[ 0 ].artifactSha256;
    const response = await researchFile( studyUrl );
    const bytes = await response.arrayBuffer();
    if ( !( await matchesDigest( bytes, digest ) ) ) throw new Error( 'Numerical record mismatch' );
    const data = JSON.parse( new TextDecoder().decode( bytes ) );
    if (
        data.schema !== 1 ||
        typeof data.source !== 'string' ||
        !( await matchesDigest( new TextEncoder().encode( data.source ), data.sourceSha256 ) ) ||
        Object.keys( data.results ).length !== records.length ||
        new Set( records.map( ( r ) => r.claimId ) ).size !== records.length
    )
        throw new Error( 'Numerical bundle mismatch' );
    for ( const e of records ) {
        const s = recordedStudy( e );
        const r = data.results[ e.claimId ];
        const c = atlas.claims.find( ( c ) => c.id === e.claimId );
        if (
            !s ||
            !r ||
            e.artifactSha256 !== digest ||
            r.id !== e.claimId ||
            r.grade !== s.grade ||
            r.scope !== s.scope ||
            r.fingerprint !== s.fingerprint ||
            r.paperSha256 !== s.paperSha256 ||
            ( e.claimId === figure4.id &&
                ( r.edition !== figure4.edition ||
                    r.url !== figure4.url ||
                    r.locator !== figure4.locator ) ) ||
            c?.section !== 'numerical' ||
            c.sourceVersion !== r.edition ||
            c.sourceUrl !== r.url ||
            c.locator !== r.locator ||
            r.run?.claimId !== c.id ||
            ( e.claimId === 'N3-figure-1@1' &&
                ( typeof r.figureCheck !== 'string' ||
                    !r.figureCheck.includes( s.paperSha256 ) ||
                    !( await matchesDigest(
                        new TextEncoder().encode( r.figureCheck ),
                        r.figureCheckSha256,
                    ) ) ) ) ||
            ( e.claimId !== 'N3-figure-1@1' &&
                ( r.figureCheck !== undefined || r.figureCheckSha256 !== undefined ) ) ||
            r.run?.alternate !== false
        )
            throw new Error( 'Numerical result mismatch' );
    }
    retain( studyUrl, bytes );
    return { ...data, digest };
}
