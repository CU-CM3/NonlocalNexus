import assert from 'node:assert/strict';
import { data } from './fixture.mjs';
import test from 'node:test';
import { paperRoads, groupRoads } from '../src/connection-roads.js';
import { paperRoadRoutes } from '../src/paper-roads.js';
import { groupLinks, overviewRoutes } from '../src/paper-group-connections.js';
import { paperGroupLayout } from '../src/paper-groups.js';
import { paperConnections, relationTypes } from '../src/paper-relations.js';
import { dotPositions, paperDotSize, subgraphLayout } from '../src/paper-network.js';

const links = paperConnections( data );

function route( id, start, end, type = 'citation' ) {
    return {
        link: { id, type },
        points: [
            { x: start, y: 10 },
            { x: end, y: 10 },
        ],
    };
}
const ids = ( road ) =>
    road.links
        .map( ( link ) => link.id )
        .sort()
        .join( ',' );

test( 'only the common interval merges, including through a crossing', () => {
    const first = route( 'a', 0, 120 );
    const second = route( 'b', 40, 160 );
    const crossing = {
        link: { id: 'c', type: 'citation' },
        points: [
            { x: 80, y: 0 },
            { x: 80, y: 160 },
        ],
    };
    const roads = paperRoads( [ first, second, crossing ], 1 );
    assert.deepEqual( roads.map( ids ).sort(), [ 'a', 'a,b', 'b', 'c' ] );
    const merged = roads.find( ( item ) => ids( item ) === 'a,b' );
    assert.equal( merged.d, 'M40,10 L120,10' );
    assert.equal( merged.links[ 0 ], first.link );
    assert.equal( merged.links[ 1 ], second.link );
    assert.ok( merged.width > roads.find( ( item ) => ids( item ) === 'a' ).width );
    assert.ok( merged.arrowD );
    assert.equal( paperRoads( [ second ], 1 )[ 0 ].d, 'M40,10 L160,10' );
} );

test( 'opposite directions and distinct types retain separate lanes, undirected links can share', () => {
    const paths = [
        route( 'a', 0, 100 ),
        route( 'b', 100, 0 ),
        route( 'c', 100, 0 ),
        route( 'd', 0, 100, 'comparison' ),
        route( 'e', 100, 0, 'comparison' ),
        route( 'f', 0, 100, 'framework' ),
        route( 'g', 0, 100, 'problem' ),
    ];
    const original = structuredClone( paths );
    const roads = paperRoads( paths, 1 );
    assert.deepEqual( roads.map( ids ).sort(), [ 'a', 'b,c', 'd,e', 'f', 'g' ] );
    assert.equal( new Set( roads.map( ( road ) => road.d.split( ',' )[ 1 ].split( ' ' )[ 0 ] ) ).size, 5 );
    assert.match( roads.find( ( road ) => ids( road ) === 'b,c' ).d, /^M100,.* L0,/ );
    for ( const item of roads ) assert.equal( Boolean( item.arrowD ), relationTypes[ item.type ].directed );
    assert.deepEqual( paths, original );
} );

test( 'a shared bend stays connected and the following branch has only its own members', () => {
    const a = route( 'a', 0, 100 );
    const b = route( 'b', 0, 100 );
    a.points.push( { x: 100, y: 200 } );
    b.points.push( { x: 100, y: 150 }, { x: 190, y: 150 } );
    const roads = paperRoads( [ a, b, route( 'c', 100, 0 ) ], 1 );
    const shared = roads.find( ( item ) => item.links.length > 1 );
    assert.equal( shared.d, 'M0,5.5 L100,5.5 M100,5.5 L100,150' );
    assert.equal( ids( shared ), 'a,b' );
    assert.equal( roads.find( ( item ) => ids( item ) === 'a' ).d, 'M100,150 L100,200' );
    assert.equal( roads.find( ( item ) => ids( item ) === 'b' ).d, 'M100,150 L190,150' );
} );

test( 'each group lane has exactly one type and direction and respects filters and counts', () => {
    for ( const portrait of [ false, true ] ) {
        const { groups } = paperGroupLayout( data.papers, portrait );
        for ( const zoom of [ 0.1, 0.25, 0.4 ] ) {
            for ( const types of [ Object.keys( relationTypes ), [ 'framework', 'comparison' ], [] ] ) {
                const pairs = groupLinks( groups, links, new Set( types ) );
                const routes = overviewRoutes( groups, pairs, zoom, portrait );
                const { roads, counts } = groupRoads( routes, groups, zoom );
                assert.equal( counts.length, pairs.length );
                for ( const pair of pairs ) {
                    const lanes = roads.filter( ( item ) => item.pair === pair.key );
                    assert.deepEqual(
                        lanes
                            .flatMap( ( item ) => item.links )
                            .sort( ( a, b ) => a.id.localeCompare( b.id ) ),
                        [ ...pair.links ].sort( ( a, b ) => a.id.localeCompare( b.id ) ),
                    );
                    assert.equal( new Set( lanes.map( ( item ) => item.d ) ).size, lanes.length );
                    for ( const lane of lanes ) {
                        assert.ok( lane.links.every( ( link ) => lane.type === link.type ) );
                        if ( !lane.directed ) assert.equal( lane.arrowD, '' );
                        else {
                            const sources = groups.find(
                                ( group ) => group.name === lane.first,
                            ).paperIds;
                            assert.ok( lane.links.every( ( link ) => sources.includes( link.from ) ) );
                            assert.ok( lane.arrowD, lane.key );
                        }
                    }
                }
            }
        }
    }
} );

test( 'every source record stays available on cards and dots in both orientations', () => {
    for ( const { groups, positions } of [
        paperGroupLayout( data.papers ),
        paperGroupLayout( data.papers, true ),
        subgraphLayout( data.papers, 1440, 900 ),
        subgraphLayout( data.papers, 390, 844 ),
    ] ) {
        const reps = new Map( [ ...positions.keys() ].map( ( key ) => [ key, key ] ) );
        const routes = paperRoadRoutes( positions, reps, groups, links );
        for ( const zoom of [ 0.07, 0.12, 0.18, 0.4, 0.8, 1.6 ] ) {
            const size = paperDotSize( zoom );
            const roads = paperRoads( routes, zoom, size ? dotPositions( positions, size ) : null );
            assert.deepEqual( new Set( roads.flatMap( ( item ) => item.links ) ), new Set( links ) );
            for ( const item of roads ) {
                assert.ok( item.links.every( ( link ) => link.type === item.type ) );
                assert.equal( new Set( item.links ).size, item.links.length );
                assert.doesNotMatch( item.d + item.arrowD, /NaN|undefined|Infinity/ );
                assert.ok( item.width > 0 && item.hitWidth >= item.width );
            }
        }
    }
} );
