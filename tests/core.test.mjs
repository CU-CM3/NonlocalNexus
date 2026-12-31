import assert from 'node:assert/strict';
import test from 'node:test';
import {
    addressMatches,
    coreHref,
    followsDependencies,
    indexCatalog,
    paperProof,
} from '../src/core.js';
import { readSearchLocation } from '../src/search-location.js';
import { homepage } from '../scripts/site.mjs';
import { data, output } from './fixture.mjs';
const { core } = data;
const catalog = JSON.parse( output( 'data/core.json' ) );
const rows = catalog.declarations.filter( ( d ) => d.module.startsWith( 'NonLocalLib.Core.' ) );
const names = Object.keys( catalog.modules ).filter( ( name ) => name.startsWith( 'NonLocalLib.Core.' ) );

test( 'The public catalog includes Core theorems outside the twenty papers', () => {
    const index = indexCatalog( core, catalog );
    assert.equal( core.counts.papers, 20 );
    assert.equal( core.counts.coreModules, names.length );
    assert.equal( core.counts.coreDeclarations, rows.length );
    assert.equal( core.counts.coreTheorems, 3733 );
    const name = 'NonLocalLib.Core.Symbol.Normalized.inverse_gap';
    assert.ok( index.declarations.has( name ) );
    assert.equal( new URL( coreHref( '', name ), homepage ).searchParams.get( 'declaration' ), name );
    const partial = { ...catalog, modules: { ...catalog.modules } };
    delete partial.modules[ names.at( -1 ) ];
    assert.throws( () => indexCatalog( core, partial ), /Incomplete Core library/ );
} );

test( 'Proof links require exact declaration names and registered dependencies', () => {
    const [ id, proof ] = Object.entries( core.byClaim ).find( ( [ , item ] ) => item.kind === 'full' );
    const current = proof.primary;
    const unknown = current.replace( 'NonLocalLib.Application.', 'NonLocalLib.Missing.' );
    for ( const name of [ current, unknown ] ) {
        const params = new URLSearchParams( { section: 'theory', proof: name } );
        const requested = paperProof( params, 'theory' );
        assert.equal( requested, name );
        assert.equal( addressMatches( core, id, requested ), name === current );
        const matrix = readSearchLocation(
            '#results?view=matrix&focus=' + encodeURIComponent( id ) + '&' + params,
        );
        assert.equal( matrix.matrix.proof, name );
    }
    const index = indexCatalog( core, catalog );
    const row = rows.find( ( d ) => d.requires.length );
    const dependency = row.requires[ 0 ];
    assert.ok( followsDependencies( index, row.name, [ dependency ] ) );
    const other = dependency.replace( 'NonLocalLib.Core.', 'NonLocalLib.Missing.' );
    assert.ok( !index.declarations.has( other ) );
    assert.ok( !followsDependencies( index, row.name, [ other ] ) );
} );
