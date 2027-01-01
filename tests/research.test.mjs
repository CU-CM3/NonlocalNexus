import assert from 'node:assert/strict';
import test from 'node:test';
import { artifact, branchManifest } from '../scripts/local-research.mjs';
import {
    loadResearch,
    rawRoot,
    researchURL,
    researchFile,
    matchesDigest,
} from '../src/research.js';
import { loadCatalog, validIndex } from '../src/core.js';
import { registerStudies, readStudies, checkInterior } from '../src/numerical.js';
import { resultRecord } from '../src/research-tools.js';
import { prepareReplay } from '../src/replay-worker.js';

const manifest = branchManifest();
const prefix = rawRoot + manifest.revision + '/data/';
const manifestURL = rawRoot + 'research/manifest.json';

test( 'A single research commit supplies the map, proofs, numerical files, and portable links', async ( t ) => {
    const seen = [];
    t.mock.method( globalThis, 'fetch', async ( url, options ) => {
        seen.push( url );
        assert.equal( options.credentials, 'omit' );
        if ( url === manifestURL ) return Response.json( manifest );
        assert.ok( url.startsWith( prefix ), url );
        return new Response( artifact( manifest.revision, url.slice( prefix.length ) ) );
    } );
    const data = await loadResearch();
    assert.deepEqual( seen, [ manifestURL, prefix + 'public.json' ] );
    assert.ok( validIndex( data ) );
    registerStudies( data.studies );
    const catalog = await loadCatalog( data.core );
    assert.ok( catalog.modules.size >= data.core.counts.coreModules );
    for ( const e of data.evidence.filter( ( e ) => e.kind === 'formal' ) )
        assert.ok( e.url.includes( '/blob/' + manifest.revision + '/lean/' ) );
    const zip = await researchFile( './data/NonLocalLib.zip' );
    assert.ok( await matchesDigest( await zip.arrayBuffer(), data.core.archiveSha256 ) );
    assert.ok( await checkInterior( data, matchesDigest ) );
    const replays = await readStudies( data, matchesDigest );
    assert.equal( Object.keys( replays.results ).length, Object.keys( data.studies ).length );
    assert.equal( typeof ( await prepareReplay( replays ) ), 'function' );
    assert.equal( await prepareReplay( { ...replays, source: replays.source + ' ' } ), null );
    const row = data.evidence.find( ( e ) => e.widget === 'numerical-replay' );
    const record = resultRecord( { claim: {}, evidence: [ row ] }, 'https://example.org/' );
    assert.equal( record.evidence[ 0 ].url, prefix + 'replications.json' );
    assert.equal( seen.filter( ( url ) => url === manifestURL ).length, 1 );
} );

test( 'Reject corrupt indexes and malformed revisions before selecting a snapshot', async ( t ) => {
    let count = 0;
    const mock = t.mock.method( globalThis, 'fetch', async () => {
        count++;
        return Response.json( { ...manifest, revision: '../main' } );
    } );
    await assert.rejects( loadResearch(), /manifest/ );
    assert.equal( count, 1 );
    mock.mock.mockImplementation( async ( url ) =>
        url === manifestURL ? Response.json( manifest ) : Response.json( {} ),
    );
    await assert.rejects( loadResearch(), /checksum/ );
    mock.mock.mockImplementation( async () => new Response( null, { status: 404 } ) );
    await assert.rejects( loadResearch(), /unavailable/ );
} );

test( 'A missing numerical archive cannot supply verification marks', async ( t ) => {
    t.mock.method( globalThis, 'fetch', async ( url ) => {
        if ( url === manifestURL ) return Response.json( manifest );
        if ( url === prefix + 'public.json' )
            return new Response( artifact( manifest.revision, 'public.json' ) );
        return new Response( 'broken archive' );
    } );
    const data = await loadResearch();
    assert.equal( researchURL( './data/replications.json' ), prefix + 'replications.json' );
    await assert.rejects( readStudies( data, matchesDigest ), /mismatch/ );
    assert.equal( await checkInterior( data, matchesDigest ), false );
    await assert.rejects( loadCatalog( data.core ), /checksum/ );
} );
