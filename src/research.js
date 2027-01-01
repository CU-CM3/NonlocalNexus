// Read the moving branch once. All other files must come from that exact Git commit.
const project = 'CU-CM3/NonlocalNexus';
export const rawRoot = 'https://raw.githubusercontent.com/' + project + '/';
const leanRoot = 'https://github.com/' + project + '/blob/';
let snapshot;

export function researchRevision() {
    return snapshot?.revision;
}

export function researchSource( revision, file = '' ) {
    if ( !/^[0-9a-f]{40}$/.test( revision ) ) return '';
    return file
        ? leanRoot + revision + '/' + file
        : 'https://github.com/' + project + '/tree/' + revision;
}

export async function matchesDigest( bytes, digest ) {
    if ( !globalThis.crypto?.subtle || !digest ) return false;
    const value = await crypto.subtle.digest( 'SHA-256', bytes );
    const actual = Array.from( new Uint8Array( value ), ( b ) => b.toString( 16 ).padStart( 2, '0' ) ).join(
        '',
    );
    return actual === digest;
}

export function parseManifest( manifest ) {
    if (
        manifest?.schema !== 1 ||
        typeof manifest.revision !== 'string' ||
        !/^[0-9a-f]{40}$/.test( manifest.revision ) ||
        typeof manifest.publicSha256 !== 'string' ||
        !/^[0-9a-f]{64}$/.test( manifest.publicSha256 )
    )
        throw new Error( 'Unsupported research manifest.' );
    return manifest;
}

async function request( url ) {
    const response = await fetch( url, {
        cache: 'no-cache',
        credentials: 'omit',
        signal: AbortSignal.timeout( 45000 ),
    } );
    if ( !response.ok ) throw new Error( 'Research file unavailable: ' + response.status );
    return response;
}

export async function loadResearch( root = rawRoot ) {
    const response = await request( root + 'research/manifest.json' );
    const { revision, publicSha256 } = parseManifest( await response.json() );
    const prefix = root + revision + '/';
    const bytes = await ( await request( prefix + 'data/public.json' ) ).arrayBuffer();
    if ( !( await matchesDigest( bytes, publicSha256 ) ) )
        throw new Error( 'The paper index failed the research checksum.' );
    const data = JSON.parse( new TextDecoder().decode( bytes ) );
    if (
        data.schemaVersion !== '0.2' ||
        ![ data.papers, data.claims, data.evidence ].every( Array.isArray ) ||
        !data.studies ||
        typeof data.studies !== 'object' ||
        Array.isArray( data.studies )
    )
        throw new Error( 'Incompatible research index.' );
    // The source index cannot contain its own commit hash. Pin citations here.
    for ( const record of data.evidence ) {
        if ( record.kind !== 'formal' ) continue;
        if ( !record.url?.startsWith( leanRoot + 'research/lean/' ) )
            throw new Error( 'Unexpected Lean source link.' );
        record.url = record.url.replace( leanRoot + 'research/', leanRoot + revision + '/' );
    }
    snapshot = { prefix, revision };
    return data;
}

// Only these logical URLs are used by the Lean and numerical readers.
// Portable exports always link to GitHub, even when testing with a local branch.
export function researchURL( path ) {
    return new URL( path, rawRoot + snapshot.revision + '/' ).href;
}

export function researchFile( path ) {
    return request( new URL( path, snapshot.prefix ).href );
}
