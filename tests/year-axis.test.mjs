import assert from 'node:assert/strict';
import test from 'node:test';
import { yearAxisTicks } from '../src/year-axis.js';

test( 'year ticks span the range with round, readable intervals', () => {
    assert.deepEqual( yearAxisTicks( 2000, 2021, 180 ), [ 2000, 2005, 2010, 2015, 2021 ] );
    assert.deepEqual( yearAxisTicks( 2018, 2021, 66 ), [ 2018, 2019, 2020, 2021 ] );
    assert.deepEqual( yearAxisTicks( 2000, 2021, 180, 1999 ), yearAxisTicks( 2000, 2021, 180 ) );
} );

test( 'the active year takes priority when labels overlap', () => {
    assert.deepEqual( yearAxisTicks( 2000, 2021, 180, 2001 ), [ 2001, 2005, 2010, 2015, 2021 ] );
    assert.deepEqual( yearAxisTicks( 2000, 2021, 180, 2011 ), [ 2000, 2005, 2011, 2015, 2021 ] );
    assert.deepEqual( yearAxisTicks( 2000, 2021, 20, 2015 ), [ 2015 ] );
    assert.deepEqual( yearAxisTicks( 2000, 2021, 0 ), [ 2000 ] );
} );

test( 'empty, single-year and very large ranges have finite output', () => {
    assert.deepEqual( yearAxisTicks( Infinity, -Infinity, 200 ), [] );
    assert.deepEqual( yearAxisTicks( 2021, 2000, 200 ), [] );
    assert.deepEqual( yearAxisTicks( 2020, 2020, 0 ), [ 2020 ] );
    const ticks = yearAxisTicks( -1e12, 1e12, 301, 579 );
    assert.ok( ticks.includes( 579 ) );
    assert.equal( ticks[ 0 ], -1e12 );
    assert.equal( ticks.at( -1 ), 1e12 );
    for ( let i = 1; i < ticks.length; i++ )
        assert.ok( ( ( ticks[ i ] - ticks[ i - 1 ] ) / 2e12 ) * 301 >= 22 );
} );
