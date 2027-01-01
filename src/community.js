import { normalizeDoi } from './discovery.js';
import { readReview, reviewKinds, reviewOptions, reviewTitle } from './reviews.js';
import { proposalEntry, proposalKinds, readProposal } from './proposals.js';

// No community settings means a fully functional research-only site.
export function communityOrigin( url, key ) {
    if ( !/^sb_publishable_[A-Za-z0-9_-]+$/.test( key ) || !URL.canParse( url ) ) return null;
    const endpoint = new URL( url );
    const local =
        endpoint.protocol === 'http:' &&
        [ 'localhost', '127.0.0.1', '[::1]' ].includes( endpoint.hostname );
    return ( local || endpoint.protocol === 'https:' ) &&
        !endpoint.username &&
        !endpoint.password &&
        endpoint.pathname === '/' &&
        !endpoint.search &&
        !endpoint.hash
        ? endpoint.origin
        : null;
}

const validDoi = ( doi ) => /^10\.\d{4,9}\/\S+$/.test( doi ) && doi.length <= 255;

export const contributionKinds = {
    paper: 'Paper',
    theorem: 'Theorem',
    numerical: 'Numerical result',
    ...reviewKinds,
    ...proposalKinds,
    correction: 'Correction',
    comment: 'Comment',
};

// Construct the link from a fixed resolver. Never render a user-supplied URL or HTML.
export function doiHref( doi ) {
    return 'https://doi.org/' + doi.split( '/' ).map( encodeURIComponent ).join( '/' );
}

export function submission( draft, catalog, claims = [], targets = new Map(), sources = new Map() ) {
    const kind = draft.kind ?? 'paper';
    const notes = draft.notes.trim();
    if ( !Object.hasOwn( contributionKinds, kind ) ) return { error: 'Select a contribution type.' };
    if ( notes.length > 2000 ) return { error: 'Limit the notes to 2,000 characters.' };
    if ( Object.hasOwn( reviewKinds, kind ) ) {
        const target = targets.get( draft.target_id );
        if ( target?.kind !== kind ) return { error: 'Choose a result with matching evidence.' };
        if ( !Object.hasOwn( reviewOptions[ kind ], draft.verdict ) )
            return { error: 'Select your assessment.' };
        if ( !notes ) return { error: 'Explain what you compared with the paper.' };
        return {
            kind: 'comment',
            target_id: target.claim.id,
            doi: null,
            notes,
            title: reviewTitle( kind, draft.verdict, target.revision ),
        };
    }
    const title = draft.title.trim();
    if ( !title || title.length > 300 ) return { error: 'Enter a title (1–300 characters).' };
    if ( kind !== 'paper' ) {
        const target = draft.target_id;
        if ( !notes ) return { error: 'Describe your contribution in the notes.' };
        if ( Object.hasOwn( proposalKinds, kind ) )
            return proposalEntry( draft, catalog, claims, sources );
        if (
            !target ||
            ( !catalog.some( ( item ) => item.id === target ) &&
                !claims.some( ( item ) => item.id === target ) )
        )
            return { error: 'Choose a paper or result from the current catalog.' };
        const entry = { kind, title, doi: null, notes, target_id: target };
        if ( readReview( entry ) )
            return { error: 'Choose the matching review type to submit an assessment.' };
        return entry;
    }
    const doi = normalizeDoi( draft.doi );
    if ( !validDoi( doi ) ) return { error: 'Enter a DOI, such as 10.1000/example.' };
    if ( catalog.some( ( paper ) => normalizeDoi( paper.doi ) === doi ) )
        return { error: 'The catalog already includes this paper.' };
    return { kind, title, doi, notes, target_id: null };
}

const table = '/rest/v1/community_submissions';
const pageSize = 20;
export const submissionInterval = 60;

function validEntry( row ) {
    if ( row?.status !== 'approved' || !Object.hasOwn( contributionKinds, row.kind ) ) return false;
    if ( Object.hasOwn( reviewKinds, row.kind ) || Object.hasOwn( proposalKinds, row.kind ) )
        return false;
    if ( typeof row.title !== 'string' || typeof row.notes !== 'string' ) return false;
    if ( row.doi !== null && ( typeof row.doi !== 'string' || !validDoi( row.doi ) ) ) return false;
    if ( row.kind === 'paper' ) return row.target_id === null && row.doi !== null;
    return typeof row.target_id === 'string' && !!row.target_id.trim() && !!row.notes.trim();
}

export function communityClient( url, key, send = fetch ) {
    const origin = communityOrigin( url, key );
    if ( !origin ) return null;

    async function request( path, body ) {
        const headers = { apikey: key };
        if ( body ) headers[ 'Content-Type' ] = 'application/json';
        const response = await send( origin + path, {
            method: body ? 'POST' : 'GET',
            headers,
            body: JSON.stringify( body ),
            signal: AbortSignal.timeout( 15000 ),
            cache: 'no-store',
            credentials: 'omit',
            redirect: 'error',
        } );
        if ( !response.ok ) {
            const error = new Error( 'Community request failed.' );
            error.status = response.status;
            if ( response.status === 429 ) {
                const limit = await response.json().catch( () => null );
                const details = limit?.details;
                const seconds =
                    typeof details === 'string' && /^\d+$/.test( details ) ? Number( details ) : 0;
                error.retryAfter =
                    limit?.code === 'PT429' && seconds > 0 && seconds <= submissionInterval
                        ? seconds
                        : submissionInterval;
            }
            throw error;
        }
        return response;
    }

    // A slow first render can time out a read, even after the headers arrive.
    // Retry that read once. A submission might already have reached the database.
    async function read( path ) {
        const get = async () => {
            const response = await request( path );
            return response.json();
        };
        try {
            return await get();
        } catch ( error ) {
            if ( error.name !== 'TimeoutError' && error.name !== 'AbortError' ) throw error;
            return get();
        }
    }

    return {
        async submissionsOpen() {
            const open = await read( '/rest/v1/rpc/community_submissions_open' );
            if ( typeof open !== 'boolean' ) throw new Error( 'Invalid submission status.' );
            return open;
        },
        // The server derives the visitor's IP and enforces the shared limit for every kind.
        submit: ( { kind, title, doi, notes, target_id } ) =>
            request( '/rest/v1/rpc/submit_community', { kind, title, doi, notes, target_id } ),
        // One request per page of published reviews, shared by all visible results.
        // The directory never needs the review text or posts from other releases.
        async reviewCounts( targets ) {
            const counts = new Map();
            if ( !targets.size ) return counts;
            const { revision } = targets.values().next().value;
            const titles = Object.entries( reviewOptions ).flatMap( ( [ kind, options ] ) =>
                Object.keys( options ).map(
                    ( verdict ) => '"' + reviewTitle( kind, verdict, revision ) + '"',
                ),
            );
            const limit = 500;
            const query = new URLSearchParams( {
                select: 'id,kind,title,target_id,doi,status',
                kind: 'eq.comment',
                status: 'eq.approved',
                doi: 'is.null',
                title: 'in.(' + titles.join( ',' ) + ')',
                order: 'id.asc',
                limit,
            } );
            let cursor = '';
            for ( ;; ) {
                const rows = await read( table + '?' + query );
                if ( !Array.isArray( rows ) ) throw new Error( 'Invalid review counts.' );
                for ( const row of rows ) {
                    if ( row?.status !== 'approved' || typeof row.title !== 'string' )
                        throw new Error( 'Invalid published review.' );
                    const review = readReview( row );
                    const target = targets.get( row.target_id );
                    if (
                        !target ||
                        !review ||
                        review.revision !== target.revision ||
                        review.kind !== target.kind
                    )
                        continue;
                    counts.set( row.target_id, ( counts.get( row.target_id ) || 0 ) + 1 );
                }
                if ( rows.length < limit ) return counts;
                const last = rows.at( -1 ).id;
                if ( typeof last !== 'string' || last <= cursor )
                    throw new Error( 'Invalid review page.' );
                cursor = last;
                query.set( 'id', 'gt.' + cursor );
            }
        },
        async list( offset = 0, review ) {
            const query = new URLSearchParams( {
                select: 'id,kind,title,doi,notes,target_id,status',
                status: 'eq.approved',
                order: 'created_at.desc,id.desc',
                limit: pageSize + 1,
                offset,
            } );
            if ( review ) {
                const { kind, claim, revision } = review;
                const titles = Object.keys( reviewOptions[ kind ] ).map(
                    ( verdict ) => '"' + reviewTitle( kind, verdict, revision ) + '"',
                );
                query.set( 'kind', 'eq.comment' );
                query.set( 'target_id', 'eq.' + claim.id );
                query.set( 'title', 'in.(' + titles.join( ',' ) + ')' );
            }
            const rows = await read( table + '?' + query );
            if ( !Array.isArray( rows ) || !rows.every( validEntry ) )
                throw new Error( 'Invalid submission list.' );
            const items = rows.slice( 0, pageSize ).map( ( row ) => {
                const proposal = readProposal( row );
                if ( proposal ) return { ...row, ...proposal };
                const assessment = readReview( row );
                return assessment
                    ? {
                          ...row,
                          ...assessment,
                          title: reviewOptions[ assessment.kind ][ assessment.verdict ],
                      }
                    : row;
            } );
            return {
                items: review
                    ? items.filter(
                          ( item ) =>
                              item.kind === review.kind &&
                              item.target_id === review.claim.id &&
                              item.revision === review.revision,
                      )
                    : items,
                next: rows.length > pageSize ? offset + pageSize : null,
            };
        },
    };
}
