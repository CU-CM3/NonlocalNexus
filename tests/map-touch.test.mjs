import test from 'node:test';
import assert from 'node:assert/strict';
import { bindMapTouch } from '../src/map-touch.js';

function setup( dragBy, onHold ) {
    const viewport = new EventTarget();
    const captured = new Set();
    const controller = new AbortController();
    const pose = { x: 0, y: 0, z: 1 };
    viewport.setPointerCapture = ( id ) => captured.add( id );
    viewport.getBoundingClientRect = () => ( { left: 20, top: 32 } );
    bindMapTouch( viewport, {
        signal: controller.signal,
        dragBy,
        onHold,
        panBy( dx, dy ) {
            pose.x += dx;
            pose.y += dy;
        },
        zoomAt( factor, x, y ) {
            pose.x = x - ( x - pose.x ) * factor;
            pose.y = y - ( y - pose.y ) * factor;
            pose.z *= factor;
        },
    } );
    function send( type, pointerId, clientX, clientY, pointerType = 'touch' ) {
        const event = new Event( 'pointer' + type );
        viewport.dispatchEvent( Object.assign( event, { pointerId, clientX, clientY, pointerType } ) );
    }
    const click = ( detail = 1 ) =>
        viewport.dispatchEvent( new CustomEvent( 'click', { cancelable: true, detail } ) );
    return { send, captured, pose, controller, click, viewport };
}

test( 'holding a paper previews it once and releasing suppresses only its own click', ( t ) => {
    t.mock.timers.enable( { apis: [ 'setTimeout' ] } );
    const events = [];
    const { send, click, viewport } = setup( undefined, ( target ) => {
        assert.equal( target, viewport );
        events.push( 'preview' );
        return () => events.push( 'release' );
    } );
    send( 'down', 1, 30, 50 );
    t.mock.timers.tick( 100 );
    send( 'move', 1, 32, 52 );
    assert.deepEqual( events, [] );
    t.mock.timers.tick( 500 );
    assert.deepEqual( events, [ 'preview' ] );
    send( 'up', 1 );
    assert.deepEqual( events, [ 'preview', 'release' ] );
    assert.equal( viewport.dispatchEvent( new Event( 'mousedown', { cancelable: true } ) ), false );
    assert.equal( click(), false );
    assert.equal( click( 0 ), true );
    send( 'down', 2, 30, 50 );
    send( 'up', 2 );
    assert.equal( viewport.dispatchEvent( new Event( 'mousedown', { cancelable: true } ) ), true );
    assert.equal( click(), true );
    t.mock.timers.tick( 500 );
    assert.equal( events.length, 2 );
} );

test( 'drag, pinch, cancellation and teardown clear pending and active previews', ( t ) => {
    t.mock.timers.enable( { apis: [ 'setTimeout' ] } );
    for ( const action of [ 'move', 'down', 'cancel', 'abort' ] ) {
        for ( const active of [ false, true ] ) {
            const events = [];
            const { send, controller } = setup( undefined, () => {
                events.push( 'preview' );
                return () => events.push( 'release' );
            } );
            send( 'down', 1, 30, 50 );
            if ( active ) t.mock.timers.tick( 500 );
            if ( action === 'abort' ) controller.abort();
            else send( action, action === 'down' ? 2 : 1, 130, 50 );
            t.mock.timers.tick( 500 );
            assert.deepEqual( events, active ? [ 'preview', 'release' ] : [] );
        }
    }
} );

test( 'a tap stays with its paper while a drag captures the pointer and pans', () => {
    const { send, captured, pose, controller } = setup();
    send( 'down', 1, 70, 90 );
    send( 'move', 1, 72, 93 );
    send( 'up', 1 );
    send( 'down', 2, 70, 90, 'mouse' );
    send( 'move', 2, 100, 100, 'mouse' );
    assert.equal( captured.size, 0 );
    assert.deepEqual( pose, { x: 0, y: 0, z: 1 } );
    send( 'down', 3, 70, 90 );
    send( 'move', 3, 73, 90 );
    send( 'move', 3, 79, 92 );
    send( 'move', 3, 94, 78 );
    assert.deepEqual( captured, new Set( [ 3 ] ) );
    controller.abort();
    send( 'move', 3, 150, 160 );
    assert.deepEqual( pose, { x: 24, y: -12, z: 1 } );
} );

test( 'the pinch midpoint follows both fingers and the remaining finger continues panning', () => {
    const { send, captured, pose } = setup();
    send( 'down', 1, 100, 180 );
    send( 'down', 2, 200, 180 );
    assert.deepEqual( captured, new Set( [ 1, 2 ] ) );
    send( 'move', 1, 70, 205 );
    send( 'move', 2, 270, 205 );
    // The point (130, 148) in local coordinates must move to (150, 173) at twice the scale.
    assert.ok( Math.abs( pose.z - 2 ) < 1e-9 );
    assert.ok( Math.abs( pose.x + 130 * pose.z - 150 ) < 1e-9 );
    assert.ok( Math.abs( pose.y + 148 * pose.z - 173 ) < 1e-9 );
    const before = { ...pose };
    send( 'up', 1 );
    send( 'move', 2, 272, 202 );
    send( 'cancel', 2 );
    send( 'move', 2, 90, 100 );
    assert.deepEqual( pose, { x: before.x + 2, y: before.y - 3, z: before.z } );
} );

test( 'a short drag suppresses its click but leaves keyboard activation and the next tap intact', () => {
    const { send, click } = setup();
    send( 'down', 1, 110, 150 );
    send( 'move', 1, 117, 150 );
    send( 'up', 1 );
    assert.equal( click(), false );
    assert.equal( click( 0 ), true );
    send( 'down', 2, 117, 150 );
    send( 'up', 2 );
    assert.equal( click(), true );
} );

test( 'one touch can rotate while two touches pan and zoom', () => {
    const drags = [];
    const { send, pose, viewport, click } = setup( ( dx, dy ) => drags.push( [ dx, dy ] ) );
    send( 'down', 1, 60, 100 );
    send( 'move', 1, 72, 104 );
    // Implicit capture transfers from the paper to the viewport at the start of the drag.
    const lost = Object.assign( new Event( 'lostpointercapture' ), { pointerId: 1 } );
    Object.defineProperty( lost, 'target', { value: new EventTarget() } );
    viewport.dispatchEvent( lost );
    send( 'move', 1, 73, 106 );
    assert.deepEqual( drags, [
        [ 12, 4 ],
        [ 1, 2 ],
    ] );
    assert.deepEqual( pose, { x: 0, y: 0, z: 1 } );
    send( 'down', 2, 173, 106 );
    send( 'move', 2, 273, 106 );
    // The anchored first finger stays at position (53, 74) in the viewport.
    assert.deepEqual( pose, { x: -53, y: -74, z: 2 } );
    send( 'cancel', 2 );
    send( 'move', 1, 75, 109 );
    assert.deepEqual( drags.at( -1 ), [ 2, 3 ] );
    viewport.dispatchEvent( Object.assign( new Event( 'lostpointercapture' ), { pointerId: 1 } ) );
    send( 'move', 1, 94, 160 );
    assert.equal( drags.length, 3 );
    assert.equal( click(), false );
    send( 'down', 3, 40, 60 );
    send( 'up', 3 );
    assert.equal( click(), true );
} );
