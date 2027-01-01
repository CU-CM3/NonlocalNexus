import { execFileSync } from 'node:child_process';
import { parseManifest } from '../src/research.js';

const files = new Set( [
    'public.json',
    'core.json',
    'experiment.json',
    'replications.json',
    'NonLocalLib.zip',
] );
const git = ( ...args ) =>
    execFileSync( 'git', args, {
        cwd: new URL( '../', import.meta.url ),
        // The complete stored Lean archive is already close to 64 MiB.
        maxBuffer: 100 * 1024 * 1024,
        stdio: [ 'ignore', 'pipe', 'pipe' ],
    } );

// An ordinary clone has origin/research even before a local branch exists.
export function branchManifest() {
    for ( const ref of [ 'refs/heads/research', 'refs/remotes/origin/research' ] ) {
        try {
            git( 'show-ref', '--verify', '--quiet', ref );
        } catch {
            continue;
        }
        return parseManifest( JSON.parse( git( 'show', ref + ':manifest.json' ) ) );
    }
    throw new Error( 'Fetch the research branch and its history to run locally.' );
}

export function artifact( revision, name ) {
    if ( !/^[0-9a-f]{40}$/.test( revision ) || !files.has( name ) )
        throw new Error( 'Unknown research file' );
    return git( 'show', revision + ':data/' + name );
}

// Local readers use exactly the same manifest and JSON bytes as the public site.
// No arbitrary paths, Git objects or working-tree files are served.
export function localResearch( req, res, next ) {
    const name = req.url.split( '?' )[ 0 ];
    if ( !name.startsWith( '/__research/' ) ) return next();
    if ( ![ 'GET', 'HEAD' ].includes( req.method ) ) return res.writeHead( 405 ).end();
    try {
        const manifest = branchManifest();
        const prefix = '/__research/' + manifest.revision + '/data/';
        const bytes =
            name === '/__research/research/manifest.json'
                ? Buffer.from( JSON.stringify( manifest ) )
                : name.startsWith( prefix ) && artifact( manifest.revision, name.slice( prefix.length ) );
        if ( !bytes ) return res.writeHead( 404 ).end();
        res.writeHead( 200, {
            'Content-Type': name.endsWith( '.zip' )
                ? 'application/zip'
                : 'application/json; charset=utf-8',
            'Content-Length': bytes.length,
            'Cache-Control': 'no-store',
        } ).end( req.method === 'HEAD' ? undefined : bytes );
    } catch {
        res.writeHead( 404 ).end( 'Research file unavailable.' );
    }
}
