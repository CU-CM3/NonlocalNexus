// Exercise the published 20-paper edition without copying it into main.
// Runtime and compatibility tests use the latest manifest instead.
import { createHash } from 'node:crypto';
import { artifact } from '../scripts/local-research.mjs';
import { loadResearch, rawRoot } from '../src/research.js';
import { registerStudies } from '../src/numerical.js';

const revision = '4e4acd949e5b7611d2e0a2e6ba9d0a0be265ec59';
export const coreSource = 'https://github.com/CU-CM3/NonlocalNexus/blob/' + revision + '/lean/';
export const output = ( file ) => artifact( revision, file.replace( /^data\//, '' ) );
const body = output( 'data/public.json' );
const publicSha256 = createHash( 'sha256' ).update( body ).digest( 'hex' );
const original = globalThis.fetch;
export let data;
try {
    globalThis.fetch = async ( url ) => {
        if ( url === rawRoot + 'research/manifest.json' )
            return Response.json( { schema: 1, revision, publicSha256 } );
        if ( url === rawRoot + revision + '/data/public.json' ) return new Response( body );
        throw new Error( url );
    };
    data = await loadResearch();
    registerStudies( data.studies );
} finally {
    globalThis.fetch = original;
}
