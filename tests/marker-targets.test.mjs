import assert from 'node:assert/strict';
import test from 'node:test';
import { hitRadius, markerTarget } from '../src/marker-targets.js';

const node = ( id, x, y ) => ( { paper: { id }, x, y } );
const origin = node( 'A', 30, 40 );

test( 'isolated and tangent markers keep their full circular targets', () => {
    const tangent = node( 'B', 30, 40 - 2 * hitRadius );
    const far = node( 'C', 50, 55 );
    assert.deepEqual( markerTarget( origin, [ origin, tangent, far ] ), { points: null, nearby: [] } );
} );

test( 'overlapping targets meet halfway, independent of SVG paint order', () => {
    const right = node( 'B', 38, 40 );
    for ( const nodes of [
        [ origin, right ],
        [ right, origin ],
    ] ) {
        const leftCell = markerTarget( origin, nodes );
        const rightCell = markerTarget( right, nodes );
        assert.deepEqual( leftCell.nearby, [ right.paper ] );
        assert.deepEqual( rightCell.nearby, [ origin.paper ] );
        const xs = ( cell ) => cell.points.split( ' ' ).map( ( p ) => Number( p.split( ',' )[ 0 ] ) );
        assert.equal( origin.x + Math.max( ...xs( leftCell ) ), 34 );
        assert.equal( right.x + Math.min( ...xs( rightCell ) ), 34 );
    }
} );

test( 'multiple neighbors keep each target on its own side of every bisector', () => {
    const nodes = [
        origin,
        node( 'B', 45, 49 ),
        node( 'C', 29, 45 ),
        node( 'D', 23, 33 ),
        node( 'E', 38, 39 ),
    ];
    for ( const center of nodes ) {
        const { points } = markerTarget( center, nodes );
        const vertices = points.split( ' ' );
        assert.ok( vertices.length >= 3 );
        for ( const vertex of vertices ) {
            const [ x, y ] = vertex.split( ',' ).map( Number );
            for ( const other of nodes ) {
                const distance = Math.hypot( x + center.x - other.x, y + center.y - other.y );
                assert.ok( Math.hypot( x, y ) <= distance + 1e-8 );
            }
        }
    }
} );

test( 'coincident markers remain in the picker, with the closest papers first', () => {
    const same = node( 'B', 30, 40 );
    const next = node( 'C', 34, 45 );
    const last = node( 'D', 47, 40 );
    const { nearby } = markerTarget( origin, [ origin, last, same, next ] );
    assert.deepEqual( nearby, [ same.paper, next.paper, last.paper ] );
    assert.equal( markerTarget( origin, [ same, origin ] ).points, null );
    assert.deepEqual( markerTarget( origin, [ origin, next ] ).nearby, [ next.paper ] );
} );
