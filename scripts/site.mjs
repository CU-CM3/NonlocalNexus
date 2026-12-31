import { loadEnv } from 'vite';
import { communityOrigin } from '../src/community.js';
import { readFileSync } from 'node:fs';

// The GitHub Pages project directory is also the local preview directory.
const project = JSON.parse( readFileSync( new URL( '../package.json', import.meta.url ), 'utf8' ) );
export const homepage = new URL( project.homepage );
export const base = homepage.pathname;
export const headline = project.description;
export const title = 'Nonlocal Nexus';
export const description =
    'Explore the foundations, numerical methods, and applications of nonlocal models through papers, citations, and mathematical results.';

export function configuredCommunity( mode ) {
    const { VITE_SUPABASE_URL: url, VITE_SUPABASE_PUBLISHABLE_KEY: key } = loadEnv(
        mode,
        process.cwd(),
        'VITE_SUPABASE_',
    );
    if ( !url && !key ) return '';
    const origin = communityOrigin( url, key );
    if ( !origin )
        throw new Error( 'Set the Supabase URL and its sb_publishable_ key together, or omit both.' );
    return origin;
}
