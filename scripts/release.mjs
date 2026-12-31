import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { readFileSync, writeFileSync, existsSync } from 'node:fs';
import { hash } from '../lean/scripts/records.mjs';

const git = ( ...args ) => execFileSync( 'git', args, { encoding: 'utf8' } ).trim();
const file = 'manifest.json';
const check = process.argv.includes( '--check' );
const inputs = [ 'records', 'numerical', 'lean', 'scripts', 'data' ];
const manifest = existsSync( file ) && JSON.parse( readFileSync( file, 'utf8' ) );
const publicSha256 = hash( readFileSync( 'data/public.json' ) );

function current() {
    if ( !manifest || manifest.schema !== 1 || !/^[0-9a-f]{40}$/.test( manifest.revision ) ||
        manifest.publicSha256 !== publicSha256 ) return false;
    git( 'merge-base', '--is-ancestor', manifest.revision, 'HEAD' );
    return !git( 'diff', '--name-only', manifest.revision, '--', ...inputs );
}

assert.equal( git( 'status', '--porcelain', '--', '.', ':(exclude)data' ), '',
    'Commit source changes before releasing.' );
if ( check ) {
    assert.equal( git( 'status', '--porcelain', '--', 'data' ), '' );
    assert.ok( current(), 'The manifest does not point to the tested research files.' );
} else {
    assert.equal( git( 'branch', '--show-current' ), 'research' );
    if ( git( 'status', '--porcelain', '--', 'data' ) ) {
        git( 'add', '--', 'data' );
        git( 'commit', '--only', '-m', 'build: export verified research files', '--', 'data' );
    }
    if ( !current() ) {
        // The target commit must already contain every artifact.
        const revision = git( 'rev-parse', 'HEAD' );
        writeFileSync( file, JSON.stringify( { schema: 1, revision, publicSha256 }, null, 2 ) + '\n' );
        git( 'add', '--', file );
        git( 'commit', '--only', '-m', 'chore: publish research snapshot ' + revision.slice( 0, 12 ), '--', file );
    }
}
console.log( readFileSync( file, 'utf8' ) );
