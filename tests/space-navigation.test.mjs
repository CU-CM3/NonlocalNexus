import assert from 'node:assert/strict';
import test from 'node:test';
import { cameraStep, panDistance, wheelDistance } from '../src/space-navigation.js';

const step = ( ...keys ) => cameraStep( new Set( keys ), 0.05 );
const near = ( value, expected ) => assert.ok( Math.abs( value - expected ) < 1e-9 );

test( 'a held pan stops at the last paper and can reverse after an offscreen drag', () => {
    const nodes = [
        { x: 15, y: 80 },
        { x: 40, y: 20 },
    ];
    assert.equal( panDistance( nodes, 'x', 300, -24 ), -8 );
    assert.equal( panDistance( nodes, 'y', 110, 80 ), 58 );
    const outside = [ { x: -200, y: 120 } ];
    near( panDistance( outside, 'x', 300, -30 ), 0 );
    assert.equal( panDistance( outside, 'x', 300, 30 ), 30 );
} );

test( 'camera translation is relative to the screen, with a constant diagonal speed', () => {
    const right = step( 'right' );
    const diagonal = step( 'right', 'up' );
    assert.ok( right.dx < 0 && diagonal.dy > 0 );
    near( Math.hypot( diagonal.dx, diagonal.dy ), Math.abs( right.dx ) );
    near( step( 'left' ).dx, -right.dx );
    near( step( 'down' ).dy, -step( 'up' ).dy );
    near( step( 'left', 'right' ).dx, 0 );
    near( step( 'up', 'down' ).dy, 0 );
} );

test( 'zoom is reversible and independent of display frame rate', () => {
    const closer = step( 'closer' ).scale;
    assert.ok( closer > 1 );
    near( closer * step( 'farther' ).scale, 1 );
    near( step( 'closer', 'farther' ).scale, 1 );
    const held = new Set( [ 'closer', 'right' ] );
    for ( const fps of [ 30, 60, 120 ] ) {
        const frame = cameraStep( held, 1 / fps );
        near( frame.scale ** fps, closer ** 20 );
        near( frame.dx * fps, step( 'right' ).dx * 20 );
    }
} );

test( 'rotation does not change zoom or translate the scene', () => {
    const turn = step( 'turn-up', 'turn-right' );
    assert.ok( turn.pitch > 0 && turn.yaw > 0 );
    near( turn.dx, 0 );
    near( turn.dy, 0 );
    near( turn.scale, 1 );
} );

test( 'wheel notches and trackpads zoom in the same direction and limit large jumps', () => {
    const wheel = ( deltaY, deltaMode = 0, ctrlKey = false ) =>
        wheelDistance( { deltaY, deltaMode, ctrlKey }, 800 );
    near( wheel( 16 ), wheel( 1, 1 ) );
    near( wheel( 1, 2 ), wheel( 800 ) );
    near( wheel( 10000 ), -wheel( -10000 ) );
    assert.ok( wheel( -10000 ) < Math.log( 1.4 ) );
    assert.ok( wheel( -3, 0, true ) > wheel( -3 ) && wheel( -3 ) > 0 );
} );
