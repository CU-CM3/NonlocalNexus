import { matchesDigest } from './core.js';

// Review the complete downloadable program before changing this pin. A checksum
// supplied by the archive alone cannot authorize a new program to run.
const trustedSources = new Set( [
    'f6ea406976e5d017faec3294f4f293448589c703b88e4c583e8807210f9b85c4', // Four cases
    'e92f32592c7b592c8830bb1738ccc5ad439d3c713ec694613d47eb914374d232', // Ten cases
] );
const cliStart = '\nconst [ id, option ] = process.argv.slice( 2 );\n';

export async function prepareReplay( { source, sourceSha256 } ) {
    if (
        typeof source !== 'string' ||
        !trustedSources.has( sourceSha256 ) ||
        !( await matchesDigest( new TextEncoder().encode( source ), sourceSha256 ) )
    )
        return null;

    // Keep the reviewed module intact up to the Node-only entry point.
    // Pass the two public inputs as data, never as part of the worker script.
    const end = source.lastIndexOf( cliStart );
    if ( end < 0 ) return null;
    const program = new Blob(
        [
            source.slice( 0, end ),
            '\nself.onmessage = ( { data } ) => self.postMessage( runStudy( data.id, data.alternate ) );\n',
        ],
        { type: 'text/javascript' },
    );

    return async ( id, alternate, signal ) => {
        signal.throwIfAborted();
        const url = URL.createObjectURL( program );
        let worker, cancel;
        try {
            worker = new Worker( url, { type: 'module', credentials: 'omit' } );
            return await new Promise( ( resolve, reject ) => {
                cancel = () => reject( signal.reason );
                signal.addEventListener( 'abort', cancel, { once: true } );
                worker.onmessage = ( { data } ) => resolve( data );
                worker.onerror = worker.onmessageerror = () => reject( new Error( 'Replay failed' ) );
                worker.postMessage( { id, alternate } );
            } );
        } finally {
            if ( cancel ) signal.removeEventListener( 'abort', cancel );
            worker?.terminate();
            URL.revokeObjectURL( url );
        }
    };
}
