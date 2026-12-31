import assert from 'node:assert/strict';
import test from 'node:test';
import {
    communityClient,
    communityOrigin,
    doiHref,
    submission,
    submissionInterval,
} from '../src/community.js';

const origin = 'https://example.supabase.co';
const key = 'sb_publishable_example';
const paper = {
    kind: 'paper',
    title: 'An example',
    doi: '10.1000/example',
    notes: 'Suggested reading.',
    target_id: null,
};

test( 'The public intake switch mirrors the database and requires a boolean response', async () => {
    let status = false;
    const client = communityClient( origin, key, async ( url, options ) => {
        assert.equal( url, origin + '/rest/v1/rpc/community_submissions_open' );
        assert.equal( options.method, 'GET' );
        assert.equal( options.headers.Authorization, undefined );
        return Response.json( status );
    } );
    assert.equal( await client.submissionsOpen(), false );
    status = true;
    assert.equal( await client.submissionsOpen(), true );
    status = 'false';
    await assert.rejects( client.submissionsOpen(), /Invalid submission status/ );
} );

test( 'The community panel needs an explicit project origin and publishable key', () => {
    assert.equal( communityClient(), null );
    assert.equal( communityOrigin( origin, 'sb_secret_example' ), null );
    assert.equal( communityOrigin( 'http://example.com', key ), null );
    assert.equal( communityOrigin( origin + '/unexpected', key ), null );
    assert.equal( communityOrigin( origin + '/', key ), origin );
    assert.equal( communityOrigin( 'http://127.0.0.1:54321', key ), 'http://127.0.0.1:54321' );
} );

test( 'A submission cannot copy catalog records or supply an approval', () => {
    const draft = {
        ...paper,
        doi: ' https://doi.org/10.1000/EXAMPLE ',
        target_id: 'N3',
        status: 'approved',
    };
    assert.deepEqual( submission( draft, [] ), paper );
    assert.match( submission( draft, [ paper ] ).error, /already/ );
    for ( const fields of [
        { title: ' ' },
        { title: 'a'.repeat( 301 ) },
        { doi: 'bad' },
        { notes: 'n'.repeat( 2001 ) },
    ] )
        assert.ok( submission( { ...draft, ...fields }, [] ).error );
    assert.equal( doiHref( '10.1000/a?#b' ), 'https://doi.org/10.1000/a%3F%23b' );
} );

test( 'Other contributions require a catalog target and never send a stale paper DOI', () => {
    const catalog = [ { id: 'N3' } ];
    const claims = [ { id: 'N3-t3-10@1', paperId: 'N3' } ];
    for ( const kind of [ 'theorem', 'numerical', 'correction', 'comment' ] ) {
        const entry = { ...paper, kind, target_id: 'N3' };
        for ( const target_id of [ catalog[ 0 ].id, claims[ 0 ].id ] ) {
            assert.deepEqual( submission( { ...entry, target_id }, catalog, claims ), {
                ...entry,
                target_id,
                doi: null,
            } );
        }
        assert.ok( submission( { ...entry, title: ' ' }, catalog, claims ).error );
        assert.ok( submission( { ...entry, notes: ' ' }, catalog, claims ).error );
        for ( const target_id of [ undefined, null, '', 'missing' ] )
            assert.match(
                submission( { ...entry, target_id }, catalog, claims ).error,
                /Choose a paper/,
            );
    }
    assert.ok( submission( { ...paper, kind: 'approval' }, catalog ).error );
} );

test( 'Visitors submit via the moderated RPC with only the publishable key', async () => {
    const calls = [];
    const client = communityClient( origin, key, async ( address, options ) => {
        const url = new URL( address );
        assert.equal( url.origin, origin );
        assert.equal( options.headers.apikey, key );
        assert.equal( options.headers.Authorization, undefined );
        assert.equal( options.credentials, 'omit' );
        assert.equal( options.redirect, 'error' );
        calls.push( { url, ...options } );
        if ( options.method === 'GET' )
            return Response.json( [ { ...paper, id: '123', status: 'approved' } ] );
        return new Response( null, { status: 204 } );
    } );
    await client.submit( { ...paper, status: 'approved', ip: '127.0.0.1', user_id: 'other' } );
    assert.equal( ( await client.list() ).items[ 0 ].status, 'approved' );
    assert.equal( calls.length, 2 );
    const [ insert, feed ] = calls;
    assert.equal( insert.url.pathname, '/rest/v1/rpc/submit_community' );
    assert.equal( insert.method, 'POST' );
    assert.deepEqual( insert.headers, { apikey: key, 'Content-Type': 'application/json' } );
    assert.deepEqual( JSON.parse( insert.body ), paper );
    assert.equal( feed.url.pathname, '/rest/v1/community_submissions' );
    assert.equal( feed.url.searchParams.get( 'status' ), 'eq.approved' );
    assert.equal( feed.url.searchParams.get( 'select' ), 'id,kind,title,doi,notes,target_id,status' );
} );

test( 'All submission types share one IP limit and accept the server retry time', async () => {
    assert.equal( submissionInterval, 60 );
    const client = communityClient( origin, key, async ( address, { body } ) => {
        assert.equal( address, origin + '/rest/v1/rpc/submit_community' );
        assert.equal( JSON.parse( body ).status, undefined );
        return Response.json( { code: 'PT429', message: 'Wait', details: '45' }, { status: 429 } );
    } );
    for ( const kind of [ 'paper', 'theorem', 'numerical', 'correction', 'comment' ] ) {
        const draft = kind === 'paper' ? paper : { ...paper, kind, target_id: 'N3', doi: null };
        await assert.rejects( client.submit( draft ), { status: 429, retryAfter: 45 } );
    }
} );

test( 'Unexpected rate-limit responses use a 60 second wait', async () => {
    for ( const details of [ undefined, '0', '-10', '1.5', '61', 'bad', null, true ] ) {
        const client = communityClient( origin, key, async () =>
            Response.json( { code: 'PT429', details }, { status: 429 } ),
        );
        await assert.rejects( client.submit( paper ), { status: 429, retryAfter: 60 } );
    }
    const client = communityClient( origin, key, async () => new Response( null, { status: 429 } ) );
    await assert.rejects( client.submit( paper ), { status: 429, retryAfter: 60 } );
} );

test( 'The community feed can contain a mix of papers and comments', async () => {
    const first = { ...paper, id: '1', status: 'approved' };
    const second = { ...first, kind: 'comment', doi: null, target_id: 'N3', id: '2' };
    const client = communityClient( origin, key, async () => Response.json( [ first, second ] ) );
    assert.deepEqual( ( await client.list() ).items, [ first, second ] );
    second.doi = first.doi;
    assert.deepEqual( ( await client.list() ).items, [ first, second ] );
    second.target_id = null;
    await assert.rejects( client.list(), /Invalid submission/ );
    second.target_id = 'N3';
    second.kind = 'approval';
    await assert.rejects( client.list(), /Invalid submission/ );
} );

test( 'Non-public rows never enter the community feed, even on a bad response', async () => {
    const client = communityClient( origin, key, async () =>
        Response.json( [ { ...paper, status: 'pending' } ] ),
    );
    await assert.rejects( client.list(), /Invalid submission/ );
} );
