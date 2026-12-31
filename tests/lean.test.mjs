import assert from 'node:assert/strict';
import { readFile } from 'node:fs/promises';
import test from 'node:test';
import { modules, read } from '../lean/scripts/modules.mjs';
import { hash, modulePath } from '../lean/scripts/records.mjs';
import { closure, verifyCoverage } from '../lean/scripts/report.mjs';
const audit = JSON.parse( read( 'audit.json' ) );
const targets = JSON.parse( read( 'targets.json' ) );
const output = async ( path ) =>
    JSON.parse( await readFile( new URL( '../data/' + path, import.meta.url ), 'utf8' ) );
const { core } = await output( 'public.json' );
const catalog = await output( 'core.json' );
const names = modules( 'NonLocalLib.Core' );
const rows = audit.declarations.filter( ( d ) => d.module.startsWith( 'NonLocalLib.Core.' ) );
test( 'The Core build includes every reviewed source and public declaration', () => {
    assert.deepEqual( audit.imports.NonLocalLib, [ 'NonLocalLib.Core' ] );
    assert.deepEqual( audit.imports[ 'NonLocalLib.Core' ], names );
    assert.equal( names.length, 893 );
    assert.equal( rows.length, 5082 );
    assert.equal( rows.filter( ( d ) => d.kind === 'theorem' ).length, 3733 );
    assert.deepEqual( new Set( rows.map( ( d ) => d.module ) ), new Set( names ) );
    const files = names.map( ( name ) => {
        assert.ok( audit.imports[ name ].every( ( dep ) => !dep.startsWith( 'NonLocalLib.Application' ) ) );
        return [ name, hash( read( modulePath( name ) ) ) ];
    } );
    assert.equal(
        hash( JSON.stringify( files ) ),
        '9373a41ea186d8994e5ea9c79b11d55f0f81a7223710d89a66fb369e2cc12821',
    );
    assert.equal(
        hash( JSON.stringify( rows ) ),
        '9ffad0c236e9c1a80512e703d11ae7026d51b86f766aa18cae02e765bbe7ff01',
    );
    assert.equal( audit.constants, 16708 );
    assert.equal( audit.mathlibModulesUsed.length, 1016 );
    assert.equal( Object.keys( audit.imports ).length, 1357 );
    assert.throws( () => modulePath( 'NonLocalLib.Unknown.Profile' ) );
    for ( const d of audit.declarations ) {
        const layer = d.module.split( '.' )[ 1 ];
        assert.ok( [ 'Core', 'Application' ].includes( layer ) );
        assert.ok( d.name.startsWith( 'NonLocalLib.' + layer + '.' ) );
    }
} );

test( 'The two BondScale name exceptions apply only to the reviewed declarations', () => {
    const name = 'NonLocalLib.Core.BondScale';
    const source = read( modulePath( name ) );
    const directive = 'set_option linter.dupNamespace false in';
    const parts = source.split( directive );
    assert.equal( parts.length, 3 );
    assert.match( parts[ 1 ], /^\n\/--[^]*?\nstructure Core / );
    assert.match( parts[ 2 ], /^\nomit [^]*?\ntheorem Core\.scaled_nonneg / );
    assert.equal( hash( source ), audit.files[ modulePath( name ) ] );
} );

test( 'The public catalog includes Core theorems outside the twenty papers', () => {
    const index = {
        modules: new Map( Object.entries( catalog.modules ) ),
        declarations: new Map( catalog.declarations.map( ( d ) => [ d.name, d ] ) ),
    };
    const starts = audit.declarations.filter( ( d ) => d.claim ).map( ( d ) => d.name );
    const used = new Set( closure( audit.declarations, starts ) );
    assert.equal( core.counts.papers, 20 );
    assert.equal( core.counts.coreModules, names.length );
    assert.equal( core.counts.coreDeclarations, rows.length );
    assert.equal( core.counts.coreTheorems, 3733 );
    assert.equal( core.counts.usedCoreTheorems, 763 );
    assert.equal( rows.filter( ( d ) => d.kind === 'theorem' && !used.has( d.name ) ).length, 2970 );
    for ( const name of names ) {
        const file = index.modules.get( name );
        assert.equal( file.filename, modulePath( name ) );
        assert.equal( hash( file.source ), audit.files[ file.filename ] );
    }
    for ( const d of rows ) {
        assert.deepEqual( index.declarations.get( d.name ), d );
    }
    const name = 'NonLocalLib.Core.Symbol.Normalized.inverse_gap';
    assert.ok( index.declarations.has( name ) );
} );

test( 'Edition reviews reject changed theorem types and imported sources', () => {
    const changed = structuredClone( audit );
    const review = Object.values( JSON.parse( read( 'editions.json' ) ) ).flatMap( ( entry ) =>
        Object.values( entry.full || {} ),
    );
    assert.equal( review.length, 119 );
    const primary = new Set( review.map( ( proof ) => proof.name ) );
    const item = changed.declarations.find(
        ( d ) => primary.has( d.name ) && d.signature.includes( 'NonLocalLib.Core.' ),
    );
    const signature = item.signature;
    item.signature += ' → False';
    assert.throws( () => verifyCoverage( changed, targets ), /Reviewed proof changed/ );
    item.signature = signature;
    const reachable = new Set( [ item.module ] );
    for ( const name of reachable ) {
        for ( const dep of changed.imports[ name ] ) {
            if ( Object.hasOwn( changed.imports, dep ) ) reachable.add( dep );
        }
    }
    const imported = [ ...reachable ].find( ( name ) => name.startsWith( 'NonLocalLib.Core.' ) );
    assert.ok( imported );
    changed.files[ modulePath( imported ) ] = hash( 'changed source' );
    assert.throws( () => verifyCoverage( changed, targets ), /Reviewed proof changed/ );
} );
