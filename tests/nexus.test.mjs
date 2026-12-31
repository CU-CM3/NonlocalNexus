import assert from 'node:assert/strict';
import { coreSource, data, output } from './fixture.mjs';
import test from 'node:test';
import { base, homepage } from '../scripts/site.mjs';
import { bibliography } from '../src/bibliography.js';
import { searchCatalog } from '../src/catalog.js';
import { galaxyAtlas } from '../src/galaxy/atlas.js';
import { guideExamples } from '../src/galaxy/guide.js';
import { mapRecords } from '../src/galaxy/mapRecords.js';
import { adjacency, reachableNodes } from '../src/galaxy/paths.js';
import { indexCatalog, coreHref, matchesDigest, validIndex } from '../src/core.js';
import { isStudyRecord, studies, studyFile } from '../src/numerical.js';
import { previewPacket } from '../src/packet-import.js';
import { packetPrompt, researchPacket } from '../src/research-packet.js';
import { externalEvidenceBrief } from '../src/research-tools.js';
import { exportResults, findResults, indexResults, resultHref } from '../src/result-search.js';
import { createPageIndex, linkHref, paperHref, readerHref } from '../src/router/index.js';
import { matrixHref, readSearchLocation, searchHref } from '../src/search-location.js';
import { resultMarks } from '../src/verification.js';

const index = createPageIndex( data );
const rows = indexResults( data, index );
const ids = ( records ) => new Set( records.map( ( row ) => row.id ) );
const selection = new Set(
    'C2 N2 S02 N3 S12 S01 S03 S04 S05 S06 S13 S14 S09 S08 S10 C10 F7 N10 P1 N7'.split( ' ' ),
);

test( 'The initial release has the expected twenty papers and public claims', () => {
    assert.equal( data.title, 'Nonlocal Nexus' );
    assert.equal( data.papers.length, selection.size );
    assert.deepEqual( ids( data.papers ), selection );
    assert.ok( data.claims.every( ( c ) => selection.has( c.paperId ) && c.visibility === 'public' ) );
    assert.deepEqual(
        ids( data.papers.filter( ( p ) => p.tier === 'core' ) ),
        new Set( [ 'C2', 'N2', 'S02', 'N3', 'S12' ] ),
    );
    assert.equal( rows.length, 139 );
    assert.equal( data.edges.length, 59 );
    assert.equal( data.relations.length, 14 );
    const audited = new Set(
        data.audits
            .filter( ( a ) => a.method === 'primary_bibliography' && a.result === 'matched' )
            .map( ( a ) => a.targetId ),
    );
    assert.deepEqual( audited, ids( data.edges ) );
    const dois = new Set( data.papers.map( ( p ) => p.doi.toLowerCase() ) );
    for ( const s of data.externalChecks )
        for ( const record of s.records ) assert.ok( dois.has( record.doi ) );
} );

test( 'Every paper, result and connection opens from the published map', () => {
    for ( const id of selection ) {
        assert.equal( index.resolve( paperHref( id ) ).paper.id, id );
        assert.equal( index.resolve( readerHref( id ) ).start, id );
    }
    for ( const row of rows ) {
        const page = index.resolve( resultHref( row ) );
        assert.equal( page.claimId, row.claim.id );
        assert.equal( page.paper.id, row.paper.id );
        assert.ok( page[ row.section ].some( ( entry ) => entry.claim.id === page.claimId ) );
        const explicit = paperHref( row.paper.id, row.claim.id, row.section );
        assert.equal( index.resolve( explicit ).claimSection, row.section );
    }
    for ( const link of index.links ) {
        const page = index.resolve( linkHref( link.id ) );
        assert.equal( page.link.id, link.id );
        assert.deepEqual( ids( page.endpoints ), new Set( [ link.from, link.to ] ) );
    }
    const graph = adjacency( index.links, () => false );
    assert.deepEqual( new Set( reachableNodes( graph, 'C2' ).keys() ), selection );
    assert.equal( index.resolve( paperHref( 'N5' ) ), undefined );
    const prior = index.resolve( paperHref( 'S12', 'S12-T4.10@1' ) );
    assert.ok( prior.invalidTarget );
    assert.equal( prior.alternative.id, 'S12-T4.10@2' );
} );

test( 'The Galaxy view and its export use only the selected papers', () => {
    const galaxy = galaxyAtlas( data, data.papers, index.links );
    const records = mapRecords( galaxy );
    assert.equal( records.format, 'nonlocal-nexus.galaxy-relations' );
    assert.deepEqual( ids( records.papers ), selection );
    assert.equal( records.systems.length, 4 );
    assert.equal( records.results.length, rows.length );
    assert.equal( records.paperLinks.length, index.links.length );
    assert.ok( guideExamples( galaxy ).path );
    assert.equal( guideExamples( galaxy ).experiment.claim.id, 'N3-interior-demo@1' );
} );

test( 'Search, result exports and packet imports retain the deployment path', () => {
    for ( const p of data.papers ) {
        for ( const query of [ p.id.toLowerCase(), p.doi, 'https://doi.org/' + p.doi, p.title ] )
            assert.deepEqual( ids( searchCatalog( data.papers, query ) ), new Set( [ p.id ] ) );
    }
    assert.equal( searchCatalog( data.papers, 'N5' ).length, 0 );
    const filters = { query: 'N3 T4', section: 'theory' };
    const matches = findResults( rows, filters );
    assert.equal( matches.length, 1 );
    assert.equal( matches[ 0 ].claim.id, 'N3-t3-10@1' );
    assert.equal( readSearchLocation( searchHref( 'discovery', { query: 'F7' } ) ).filters.query, 'F7' );
    assert.equal( new URL( matrixHref( matches[ 0 ], filters ), homepage ).pathname, base );
    const selected = [ ...matches, ...findResults( rows, { query: 'N3', section: 'numerical' } ) ];
    const packet = researchPacket( selected, homepage.href );
    assert.ok( packetPrompt( packet ).includes( homepage.href + '#paper/N3/' ) );
    for ( const file of [ packet, exportResults( selected, {}, homepage.href ) ] ) {
        const copy = JSON.parse( JSON.stringify( file ) );
        assert.ok( copy.results.every( ( r ) => r.nexusUrl.startsWith( homepage.href + '#paper/N3/' ) ) );
        const preview = previewPacket( copy, rows, [], homepage.href );
        assert.equal( preview.additions.length, selected.length );
        assert.deepEqual( preview.missing, [] );
        assert.deepEqual( preview.changes, [] );
    }
    assert.equal( bibliography( data.papers ).match( /@article\{/g ).length, selection.size );
} );

test( 'External evidence exports retain the date and link to the Nexus record', () => {
    const paper = index.items.get( 'F7' );
    const sources = data.externalChecks;
    const checks = index.checksFor( paper );
    assert.equal( checks.length, 1 );
    for ( const catalog of [ true, false ] ) {
        const brief = externalEvidenceBrief( {
            paper,
            checks,
            sources,
            catalog,
            base: homepage.href,
        } );
        const record = brief.external[ 0 ];
        const source = sources.find( ( item ) => item.project === record.project );
        assert.ok( source.updatedAt );
        assert.equal( record.nexusUpdatedAt, source.updatedAt );
        assert.ok( !Object.hasOwn( record, 'atlasUpdatedAt' ) );
        const url = new URL( brief.paper.nexusUrl );
        assert.equal( url.pathname, base );
        if ( catalog ) assert.equal( readSearchLocation( url.hash ).filters.query, paper.doi );
        else assert.equal( index.resolve( url.hash ).paper.id, paper.id );
    }
} );

test( 'The Lean index links each selected version to the correct source file', async () => {
    assert.ok( validIndex( data ) );
    const k = data.core;
    assert.equal( k.counts.papers, selection.size );
    assert.deepEqual( new Set( Object.keys( k.byClaim ) ), ids( data.claims ) );
    const body = await output( 'data/core.json' );
    assert.ok( await matchesDigest( body, k.catalogSha256 ) );
    const catalog = indexCatalog( k, JSON.parse( body ) );
    const sourceArchive = await output( 'data/NonLocalLib.zip' );
    assert.ok( await matchesDigest( sourceArchive, k.archiveSha256 ) );
    for ( const e of data.evidence.filter( ( item ) => item.kind === 'formal' ) ) {
        const primary = k.byClaim[ e.claimId ].primary;
        const d = catalog.declarations.get( primary );
        const mod = catalog.modules.get( d.module );
        assert.equal( d.claim, e.claimId );
        assert.equal( e.artifactSha256, mod.sha256 );
        assert.equal( e.url, coreSource + mod.filename + '#L' + d.start + '-L' + d.end );
        const address = new URL( coreHref( d.claim, d.name ), homepage );
        assert.equal( address.pathname, base );
        assert.equal( address.searchParams.get( 'lean' ), d.claim );
        assert.equal( address.searchParams.get( 'declaration' ), primary );
    }
    const damaged = structuredClone( data );
    damaged.evidence = damaged.evidence.filter( ( e ) => e.kind !== 'formal' );
    assert.equal( validIndex( damaged ), false );
} );

test( 'Replays keep the exact result and separate numerical checks from Lean proofs', async () => {
    const stored = JSON.parse( await output( studyFile ) );
    const evidence = data.evidence.filter( isStudyRecord );
    assert.deepEqual( Object.keys( stored.results ).sort(), Object.keys( studies ).sort() );
    assert.equal( evidence.length, 4 );
    for ( const { claimId } of evidence ) {
        const recorded = stored.results[ claimId ];
        assert.equal( recorded.run.claimId, claimId );
        assert.equal( recorded.run.alternate, false );
        const row = rows.find( ( r ) => r.claim.id === claimId );
        assert.deepEqual( resultMarks( row ), [ recorded.grade ] );
    }
} );
