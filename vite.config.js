import { fileURLToPath } from 'node:url';
import { defineConfig, normalizePath } from 'vite';
import vue from '@vitejs/plugin-vue';
import {
    base,
    headline,
    homepage,
    title,
    description,
    configuredCommunity,
} from './scripts/site.mjs';
import { localResearch } from './scripts/local-research.mjs';

const src = normalizePath( fileURLToPath( new URL( './src', import.meta.url ) ) );
const defaultPort = 4175;

function escapeHtml( value ) {
    return value
        .replaceAll( '&', '&amp;' )
        .replaceAll( '"', '&quot;' )
        .replaceAll( '<', '&lt;' )
        .replaceAll( '>', '&gt;' );
}

function reader() {
    const metadata = {
        TITLE: title,
        HEADLINE: headline,
        DESCRIPTION: description,
        URL: homepage.href,
    };
    const mount = ( server ) => {
        server.middlewares.use( localResearch );
    };
    return {
        name: 'nexus-reader',
        config( _, { mode } ) {
            configuredCommunity( mode );
        },
        transformIndexHtml( html ) {
            return html.replace( /__NEXUS_(TITLE|HEADLINE|DESCRIPTION|URL)__/g, ( _, key ) =>
                escapeHtml( metadata[ key ] ),
            );
        },
        configureServer: mount,
        configurePreviewServer: mount,
    };
}

export default defineConfig( {
    base,
    plugins: [ vue(), reader() ],
    resolve: { alias: { '@': src } },
    optimizeDeps: { entries: [ 'index.html' ] },
    preview: { host: '127.0.0.1', port: defaultPort },
    server: {
        host: '127.0.0.1',
        port: defaultPort,
        watch: { ignored: [ '**/.nexus-build-*/**' ] },
        fs: {
            deny: [
                '.env',
                '.env.*',
                '*.{crt,pem}',
                '**/.git/**',
                '**/supabase/**',
                '**/{docs,feed,tests,scripts,.preview}/**',
            ],
        },
    },
    build: {
        license: { fileName: 'THIRD_PARTY_LICENSES.md' },
        // WebKit can reuse a failed module preload even after a reload.
        // Let import() request the scripts. Vite still loads each view's CSS.
        modulePreload: false,
        rollupOptions: {
            output: {
                entryFileNames: 'assets/nexus.js',
                assetFileNames: 'assets/[name][extname]',
                chunkFileNames: 'assets/[name].js',
                manualChunks( id ) {
                    if ( id.includes( '/node_modules/three/' ) ) return 'three';
                    // Keep the shared formula renderer separate from the atlas readers.
                    if ( id === src + '/vendor/mathjax/tex-mml.mjs' ) return 'tex-mml';
                    // Both spatial views now use the Nexus year scale. Keep
                    // the existing shared chunk name independent of import order.
                    if ( id === src + '/year-axis.js' || id === src + '/space-navigation.js' )
                        return 'space-navigation';
                },
            },
        },
    },
} );
