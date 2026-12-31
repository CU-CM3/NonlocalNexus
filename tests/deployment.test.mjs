import assert from 'node:assert/strict';
import { readFile } from 'node:fs/promises';
import test from 'node:test';
import { outputFiles } from '../scripts/build.mjs';
import { createServer } from '../scripts/serve.mjs';
import { base, homepage } from '../scripts/site.mjs';

// Exercise the production request handler without opening a network port.
const server = createServer();
function request( url, method = 'GET' ) {
    return new Promise( ( resolve ) => {
        const result = {};
        server.emit(
            'request',
            { url, method },
            {
                writeHead( status, headers = {} ) {
                    Object.assign( result, { status, headers } );
                    return this;
                },
                end( body ) {
                    resolve( { ...result, body } );
                },
            },
        );
    } );
}

test( 'The landing page and lazy assets use the Nonlocal Nexus project directory', async () => {
    assert.equal( homepage.href, 'https://cu-cm3.github.io/NonlocalNexus/' );
    assert.equal( base, '/NonlocalNexus/' );
    const home = await request( base );
    assert.equal( home.status, 200 );
    const html = home.body.toString();
    assert.ok( html.includes( '<title>Nonlocal Nexus</title>' ) );
    assert.ok( html.includes( '<link rel="canonical" href="' + homepage.href + '"' ) );
    for ( const [ , value ] of html.matchAll( /(?:src|href)="([^"]+)"/g ) ) {
        const url = new URL( value, homepage );
        if ( url.href === 'https://github.com/CU-CM3/NonlocalNexus/blob/research/data/public.json' )
            continue;
        assert.equal( url.origin, homepage.origin );
        assert.ok( url.pathname.startsWith( base ), value );
        assert.equal( ( await request( url.pathname ) ).status, 200 );
    }
    for ( const file of outputFiles ) {
        const response = await request( base + file, 'HEAD' );
        assert.equal( response.status, 200, file );
        assert.ok( response.headers[ 'Content-Length' ] > 0, file );
        assert.equal( response.body, undefined );
        if ( !/\.(js|css|svg|html|json)$/.test( file ) || file.startsWith( 'vendor/' ) ) continue;
        const source = await readFile( new URL( '../dist/' + file, import.meta.url ), 'utf8' );
        assert.doesNotMatch( source, /NonlocalAtlasDemo|nonlocal-atlas|__NEXUS_/i, file );
        assert.doesNotMatch( source, /["']\/(?:assets\/|data\/|favicon\.svg)/, file );
    }
} );

test( 'The server preserves Lean links and serves only the public build under the project path', async () => {
    for ( const path of [ '/', base.slice( 0, -1 ) ] ) {
        const response = await request( path + '?lean=N3-t3-10%401' );
        assert.equal( response.status, 302 );
        assert.equal( response.headers.Location, base + '?lean=N3-t3-10%401' );
    }
    assert.equal( ( await request( base + '?lean=' ) ).status, 200 );
    const manifest = await request( '/__research/research/manifest.json' );
    assert.equal( manifest.status, 200 );
    const { revision } = JSON.parse( manifest.body );
    const prefix = '/__research/' + revision + '/data/';
    assert.equal(
        ( await request( prefix + 'NonLocalLib.zip' ) ).headers[ 'Content-Type' ],
        'application/zip',
    );
    assert.equal(
        ( await request( prefix + 'public.json' ) ).headers[ 'Content-Type' ],
        'application/json; charset=utf-8',
    );
    for ( const url of [
        base + 'data/public.json',
        base + 'data/NonLocalLib.zip',
        prefix + '../lean/audit.json',
        prefix + 'unknown.json',
        '/__research/main/data/public.json',
        '/data/public.json',
        base + 'src/data/nexus.json',
        base + 'core/audit.json',
        base + 'package.json',
    ] ) {
        assert.equal( ( await request( url ) ).status, 404 );
    }
} );
