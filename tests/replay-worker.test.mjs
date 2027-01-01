import assert from 'node:assert/strict';
import { resolveObjectURL } from 'node:buffer';
import { createHash } from 'node:crypto';
import test from 'node:test';
import { prepareReplay } from '../src/replay-worker.js';
import { output } from './fixture.mjs';

const pin = 'f6ea406976e5d017faec3294f4f293448589c703b88e4c583e8807210f9b85c4';
const expandedPin = 'e92f32592c7b592c8830bb1738ccc5ad439d3c713ec694613d47eb914374d232';
const source = [
    'export function runStudy() {}',
    'const [ id, option ] = process.argv.slice( 2 );',
    'console.log( id, option );',
].join( '\n' );

test( 'Neither a new archive checksum nor a forged pin authorizes changed code', async () => {
    const digest = createHash( 'sha256' ).update( source ).digest( 'hex' );
    assert.equal( await prepareReplay( { source, sourceSha256: digest } ), null );
    assert.equal( await prepareReplay( { source, sourceSha256: pin } ), null );
    assert.equal( await prepareReplay( { source, sourceSha256: expandedPin } ), null );
} );

test( 'The first replay remains usable only with its own pin', async () => {
    const first = JSON.parse( output( 'data/replications.json' ) );
    assert.equal( first.sourceSha256, pin );
    assert.equal( typeof ( await prepareReplay( first ) ), 'function' );
    assert.equal( await prepareReplay( { ...first, sourceSha256: expandedPin } ), null );
} );

test( 'Replay sends only the inputs and releases workers and URLs on all exit paths', async ( t ) => {
    // Simulate an approved module for the lifecycle test. The test above uses real SHA-256.
    t.mock.method( crypto.subtle, 'digest', async () => Buffer.from( pin, 'hex' ) );
    const replay = await prepareReplay( { source, sourceSha256: pin } );
    const original = Object.getOwnPropertyDescriptor( globalThis, 'Worker' );
    t.after( () => {
        if ( original ) Object.defineProperty( globalThis, 'Worker', original );
        else delete globalThis.Worker;
    } );
    let current;
    globalThis.Worker = class {
        constructor( url, options ) {
            assert.deepEqual( options, { type: 'module', credentials: 'omit' } );
            this.url = url;
            current = this;
        }
        postMessage( message ) {
            this.message = message;
        }
        terminate() {
            this.stopped = true;
        }
    };
    for ( const outcome of [ 'success', 'failure', 'abort' ] ) {
        const controller = new AbortController();
        const pending = replay( 'paper-id', true, controller.signal );
        const program = await resolveObjectURL( current.url ).text();
        assert.doesNotMatch( program, /process\.argv|console\.log|paper-id/ );
        assert.match( program, /runStudy\( data\.id, data\.alternate \)/ );
        assert.deepEqual( current.message, { id: 'paper-id', alternate: true } );
        if ( outcome === 'success' ) {
            current.onmessage( { data: 'result' } );
            assert.equal( await pending, 'result' );
        } else if ( outcome === 'failure' ) {
            current.onerror();
            await assert.rejects( pending, /Replay failed/ );
        } else {
            controller.abort();
            await assert.rejects( pending, { name: 'AbortError' } );
        }
        assert.ok( current.stopped );
        assert.equal( resolveObjectURL( current.url ), undefined );
    }
} );
