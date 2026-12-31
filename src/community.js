import { normalizeDoi } from './discovery.js';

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
    correction: 'Correction',
    comment: 'Comment',
};

// Construct the link from a fixed resolver. Never render a user-supplied URL or HTML.
export function doiHref( doi ) {
    return 'https://doi.org/' + doi.split( '/' ).map( encodeURIComponent ).join( '/' );
}

export function submission( draft, catalog, claims = [] ) {
    const kind = draft.kind ?? 'paper';
    const title = draft.title.trim();
    const notes = draft.notes.trim();
    if ( !Object.hasOwn( contributionKinds, kind ) ) return { error: 'Select a contribution type.' };
    if ( !title || title.length > 300 ) return { error: 'Enter a title (1–300 characters).' };
    if ( notes.length > 2000 ) return { error: 'Limit the notes to 2,000 characters.' };
    if ( kind !== 'paper' ) {
        const target = draft.target_id;
        if ( !notes ) return { error: 'Describe your contribution in the notes.' };
        if (
            !target ||
            ( !catalog.some( ( item ) => item.id === target ) &&
                !claims.some( ( item ) => item.id === target ) )
        )
            return { error: 'Choose a paper or result from the current catalog.' };
        return { kind, title, doi: null, notes, target_id: target };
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

    return {
        async submissionsOpen() {
            const response = await request( '/rest/v1/rpc/community_submissions_open' );
            const open = await response.json();
            if ( typeof open !== 'boolean' ) throw new Error( 'Invalid submission status.' );
            return open;
        },
        // The server derives the visitor's IP and enforces the shared limit for every kind.
        submit: ( { kind, title, doi, notes, target_id } ) =>
            request( '/rest/v1/rpc/submit_community', { kind, title, doi, notes, target_id } ),
        async list( offset = 0 ) {
            const query = new URLSearchParams( {
                select: 'id,kind,title,doi,notes,target_id,status',
                status: 'eq.approved',
                order: 'created_at.desc,id.desc',
                limit: pageSize + 1,
                offset,
            } );
            const response = await request( table + '?' + query );
            const rows = await response.json();
            if ( !Array.isArray( rows ) || !rows.every( validEntry ) )
                throw new Error( 'Invalid submission list.' );
            return {
                items: rows.slice( 0, pageSize ),
                next: rows.length > pageSize ? offset + pageSize : null,
            };
        },
    };
}
