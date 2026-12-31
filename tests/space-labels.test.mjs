import assert from 'node:assert/strict';
import test from 'node:test';
import { spaceLabels } from '../src/space-labels.js';

const view = { width: 320, height: 240, obstacles: [], measure: () => 100 };
const paper = { id: 'A', tier: 'core', shortTitle: 'Vector calculus', year: 2013 };
const marker = { x: 160, y: 120, paper };

test( 'a nearby marker and a partial panel leave space above the selected paper', () => {
    const nearby = { x: 108, y: 120, paper: { id: 'B' } };
    const panel = { left: 180, top: 100, right: 320, bottom: 240 };
    const drawing = { nodes: [ marker, nearby ], plates: [] };
    const { papers } = spaceLabels( drawing, { ...view, activeId: 'A', obstacles: [ panel ] } );
    assert.equal( papers.length, 1 );
    assert.equal( papers[ 0 ].text, 'Vector calculus · 2013' );
    assert.ok( papers[ 0 ].y + 10 <= nearby.y - 12 );
    assert.ok( papers[ 0 ].x + 50 <= panel.left || papers[ 0 ].y + 10 <= panel.top );
} );

test( 'labels stay within the scene and yield to higher priority labels', () => {
    const edge = { ...marker, x: 300 };
    const area = { name: 'Foundations', showName: true, center: { x: 245, y: 120 } };
    const { papers, areas } = spaceLabels( { nodes: [ edge ], plates: [ area ] }, view );
    assert.equal( papers.length, 1 );
    assert.ok( papers[ 0 ].x + 50 < edge.x );
    assert.equal( areas.length, 0 );
} );

test( 'an active label can move farther from a dense cluster but stays on screen', () => {
    const band = { left: 0, top: 74, right: 320, bottom: 166 };
    const drawing = { nodes: [ marker ], plates: [] };
    const options = { ...view, obstacles: [ band ] };
    assert.equal( spaceLabels( drawing, options ).papers.length, 0 );
    const { papers } = spaceLabels( drawing, { ...options, activeId: 'A' } );
    assert.ok( papers[ 0 ].leader );
    assert.ok( papers[ 0 ].y + 10 <= band.top || papers[ 0 ].y - 10 >= band.bottom );
    assert.equal( spaceLabels( drawing, { ...options, width: 90, activeId: 'A' } ).papers.length, 0 );
} );

test( 'a narrow screen leaves room for a selected title beside the year scale', () => {
    const axis = { left: 68, right: 110, top: 0, bottom: 240 };
    const drawing = { nodes: [ marker ], plates: [] };
    const { papers } = spaceLabels( drawing, {
        ...view,
        measure: () => 180,
        obstacles: [ axis ],
        activeId: paper.id,
    } );
    assert.equal( papers.length, 1 );
    assert.ok( papers[ 0 ].x - 90 > axis.right );
    assert.ok( papers[ 0 ].x + 90 < view.width );
    assert.equal( papers[ 0 ].leaderX, marker.x );
} );

test( 'tracing a connection adds the peer year without moving the selected label', () => {
    const peer = { x: 250, y: 50, paper: { id: 'B', shortTitle: 'Diffusion', year: 2015 } };
    const drawing = { nodes: [ peer, marker ], plates: [] };
    const options = { ...view, activeId: paper.id };
    const selected = spaceLabels( drawing, options ).papers;
    const traced = spaceLabels( drawing, { ...options, tracedId: peer.paper.id } ).papers;
    assert.equal( selected.length, 1 );
    assert.deepEqual( traced[ 0 ], selected[ 0 ] );
    assert.equal( traced[ 1 ].text, 'Diffusion · 2015' );
    assert.deepEqual( spaceLabels( drawing, { ...options, tracedId: 'removed' } ).papers, selected );
} );

test( 'the selection labels chosen papers in place of unselected core papers', () => {
    const peer = { x: 225, y: 50, paper: { id: 'B', shortTitle: 'Diffusion', year: 2015 } };
    const drawing = { nodes: [ marker, peer ], plates: [] };
    const chosen = new Set( [ 'B' ] );
    const labels = ( activeId ) =>
        spaceLabels( drawing, { ...view, chosen, activeId } ).papers.map( ( label ) => label.text );
    assert.deepEqual( labels(), [ 'Diffusion' ] );
    assert.deepEqual( labels( 'B' ), [ 'Diffusion · 2015' ] );
    assert.deepEqual( labels( 'A' ), [ 'Vector calculus · 2013', 'Diffusion' ] );
    chosen.clear();
    assert.deepEqual( labels(), [ 'Vector calculus' ] );
} );

test( 'a subgraph labels each paper once, including isolated papers', () => {
    const peer = { x: 225, y: 50, paper: { id: 'B', shortTitle: 'Diffusion', year: 2015 } };
    const single = { x: 95, y: 190, paper: { id: 'C', mapLabel: 'Control', year: 2019 } };
    const drawing = { nodes: [ single, marker, peer ], plates: [] };
    const options = { ...view, subgraph: true, activeId: 'A', tracedId: 'B' };
    assert.deepEqual(
        spaceLabels( drawing, options ).papers.map( ( label ) => label.text ),
        [ 'Vector calculus · 2013', 'Diffusion · 2015', 'Control · 2019' ],
    );
} );

test( 'zoom reveals nearby papers, years and longer labels while preserving the active paper', () => {
    const peer = {
        x: 225,
        y: 50,
        paper: { id: 'B', mapLabel: 'Diffusion', shortTitle: 'Nonlocal diffusion', year: 2015 },
    };
    const drawing = { nodes: [ peer, marker ], plates: [] };
    const labels = ( zoom ) =>
        spaceLabels( drawing, { ...view, zoom, activeId: paper.id } ).papers.map(
            ( label ) => label.text,
        );
    assert.deepEqual( labels( 1 ), [ 'Vector calculus · 2013' ] );
    assert.deepEqual( labels( 1.75 ), [ 'Vector calculus · 2013', 'Diffusion' ] );
    assert.deepEqual( labels( 2 ), [ 'Vector calculus · 2013', 'Diffusion · 2015' ] );
    assert.deepEqual( labels( 3 ), [ 'Vector calculus · 2013', 'Nonlocal diffusion · 2015' ] );
} );
