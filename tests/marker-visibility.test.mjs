import assert from 'node:assert/strict';
import test from 'node:test';
import { connectionFrame, previewBounds, visibleMarkerPosition } from '../src/marker-visibility.js';

const viewport = { left: 100, top: 60, right: 900, bottom: 660 };
const panel = { left: 480, top: 200, right: 700, bottom: 500 };

test( 'a preview chooses a clear side and moves without changing the marker', () => {
    const box = { width: 320, height: 190 };
    const point = { x: 450, y: 270 };
    const nodes = [ point, { x: 550, y: 220 } ];
    const first = previewBounds( point, nodes, 900, 600, box );
    assert.equal( first.right, 430 );
    assert.deepEqual( point, { x: 450, y: 270 } );
    const next = previewBounds( { x: 160, y: 220 }, nodes, 900, 600, box );
    assert.equal( next.top, 240 );
} );

test( 'previews fit near all four edges and on a narrow map', () => {
    const box = { width: 350, height: 226 };
    for ( const [ width, height ] of [
        [ 1200, 710 ],
        [ 390, 543 ],
        [ 390, 308.25 ],
    ] ) {
        for ( const x of [ 1, width / 2, width - 1 ] ) {
            for ( const y of [ 1, height / 2 + 0.4, height - 1 ] ) {
                const bounds = previewBounds( { x, y }, [], width, height, box );
                assert.ok( bounds.left >= 10 && bounds.right <= width - 10 );
                assert.ok( bounds.top >= 10 && bounds.bottom <= height - 10 );
                assert.ok(
                    Math.max(
                        x - bounds.right,
                        bounds.left - x,
                        y - bounds.bottom,
                        bounds.top - y,
                    ) >= 19.99,
                );
                assert.ok( bounds.maxHeight > 0 );
            }
        }
    }
} );

test( 'a second preview fits next to the first paper without covering either marker', () => {
    const selected = { x: 245, y: 275 };
    const other = { x: 576, y: 230 };
    const side = { left: 780, top: 0, right: 1140, bottom: 355 };
    const box = { width: 360, height: 235 };
    const bounds = previewBounds( other, [ selected, other ], 1152, 600, box, side, [ selected ] );
    assert.ok( bounds.top >= other.y + 20 );
    assert.ok( bounds.right <= side.left - 10 );
    assert.ok( bounds.left > selected.x + 12 );
    assert.equal( bounds.bottom - bounds.top, box.height );
} );

test( 'a second preview uses only the space above a phone sheet', () => {
    const sheet = { left: 18, top: 337.5, right: 378, bottom: 706 };
    const box = { width: 360, height: 235 };
    for ( const y of [ 16, 102.7, 166, 252, 320 ] ) {
        const bounds = previewBounds( { x: 220, y }, [], 390, 600, box, sheet );
        assert.ok( bounds.top >= 10 && bounds.bottom <= sheet.top - 10 );
        assert.ok( bounds.top - y >= 19.99 || y - bounds.bottom >= 19.99 );
        assert.ok( bounds.maxHeight >= 135 );
    }
} );

test( 'a preview keeps a pinned connection clear even if another area contains more markers', () => {
    const from = { x: 262, y: 334 };
    const to = { x: 456, y: 278 };
    const point = { x: 731, y: 180 };
    const side = { left: 1068, top: 0, right: 1428, bottom: 522 };
    const box = { width: 360, height: 224 };
    const nodes = [ from, to, point, { x: 600, y: 300 }, { x: 610, y: 280 } ];
    const bounds = previewBounds( point, nodes, 1440, 705, box, side, [ from, to ] );
    assert.ok( bounds.left > to.x + 12 );
    assert.equal( bounds.top, point.y + 20 );
} );

test( 'clear markers stay in place and clipped markers move inside the viewport', () => {
    const clear = { x: 430, y: 230 };
    assert.deepEqual( visibleMarkerPosition( clear, viewport, panel ), clear );
    assert.deepEqual( visibleMarkerPosition( { x: 80, y: 680 }, viewport, null ), { x: 116, y: 644 } );
    const tangent = { x: 464, y: 220 };
    assert.deepEqual( visibleMarkerPosition( tangent, viewport, panel ), tangent );
} );

test( 'a covered marker moves to the nearest available side of the panel', () => {
    for ( const [ point, expected ] of [
        [
            { x: 510, y: 290 },
            { x: 464, y: 290 },
        ],
        [
            { x: 690, y: 300 },
            { x: 716, y: 300 },
        ],
        [
            { x: 610, y: 205 },
            { x: 610, y: 184 },
        ],
        [
            { x: 605, y: 495 },
            { x: 605, y: 516 },
        ],
    ] ) {
        assert.deepEqual( visibleMarkerPosition( point, viewport, panel ), expected );
    }
    const bottomSheet = { left: 104, top: 404, right: 896, bottom: 650 };
    assert.deepEqual( visibleMarkerPosition( { x: 130, y: 610 }, viewport, bottomSheet ), {
        x: 130,
        y: 388,
    } );
} );

test( 'a full panel and a narrow viewport use the closest in-bounds position', () => {
    assert.deepEqual( visibleMarkerPosition( { x: 1000, y: 340 }, viewport, viewport ), {
        x: 884,
        y: 340,
    } );
    const narrow = { left: 45, top: 0, right: 65, bottom: 10 };
    assert.deepEqual( visibleMarkerPosition( { x: 0, y: 50 }, narrow, null ), { x: 55, y: 5 } );
} );

test( 'fitting a trace uses the free region that best fits its direction', () => {
    const inspector = { left: 600, right: 990, top: 0, bottom: 400 };
    const from = { x: -200, y: -150 };
    const across = connectionFrame( from, { x: 700, y: -150 }, 1000, 600, inspector, 2 );
    assert.equal( across.x, 500 );
    assert.equal( across.y, 500 );
    assert.ok( across.scale * 900 <= 1000 - 32 );
    const vertical = connectionFrame( from, { x: -200, y: 700 }, 1000, 600, inspector, 2 );
    assert.equal( vertical.x, 300 );
    assert.equal( vertical.y, 300 );
    assert.ok( vertical.scale * 850 <= 600 - 32 );
} );

test( 'a trace fits above a bottom sheet and handles coincident projections', () => {
    const sheet = { left: 12, top: 220, bottom: 590, right: 348 };
    const from = { x: 150, y: 200 };
    const to = { x: 400, y: 850 };
    const frame = connectionFrame( from, to, 360, 560, sheet, 1 );
    assert.equal( frame.x, 180 );
    assert.equal( frame.y, 110 );
    assert.ok( frame.scale > 0 && frame.scale * 650 <= sheet.top - 32 );
    const coincident = connectionFrame( from, from, 360, 560, sheet, 2 );
    assert.equal( coincident.scale, 2 );
    assert.equal( connectionFrame( from, to, 360, 560, { ...sheet, top: 0 }, 1 ), undefined );
} );
