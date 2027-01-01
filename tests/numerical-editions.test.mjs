import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import test from 'node:test';
import { data } from './fixture.mjs';
import { readStudies, registerStudies, studyCommand, studyUrl } from '../src/numerical.js';
import { matchesDigest } from '../src/research.js';

const id = 'N12-result-5@1';
const entry = {
    grade: 'some',
    fingerprint: 'e7ad15a4ae68527e2f60e6c6b50b785943f7cf78d5ff07038023499c9e6a8a45',
    paperSha256: null,
    summary: 'Finite grid',
    scope: 'Figure 4',
    alternative: 'Finer grid',
};
const later = '78c34da67e234d944bd60628352ae0028c1981d797994ab39053f27131ecf4a1';
const invalid = /Invalid numerical registration/;

test( 'Only the reviewed partial Figure 4 study may have a missing PDF checksum', ( t ) => {
    t.after( () => registerStudies( data.studies ) );
    registerStudies( { ...data.studies, [ id ]: entry } );
    assert.throws( () => registerStudies( { 'N12-result-5@2': entry } ), invalid );
    for ( const change of [
        { grade: 'run' },
        { fingerprint: '0'.repeat( 64 ) },
        { paperSha256: later },
        { paperSha256: undefined },
    ] ) {
        assert.throws( () => registerStudies( { [ id ]: { ...entry, ...change } } ), invalid );
    }
    for ( const [ key, study ] of Object.entries( data.studies ) ) {
        assert.throws( () => registerStudies( { [ key ]: { ...study, paperSha256: null } } ), invalid );
    }
} );

test( 'Matching edits to the archive and index cannot substitute a different N12 edition', async ( t ) => {
    registerStudies( { [ id ]: entry } );
    t.after( () => registerStudies( data.studies ) );
    const sha = ( body ) => createHash( 'sha256' ).update( body ).digest( 'hex' );
    const source = '/* inert test fixture */';
    const study = {
        ...entry,
        id,
        edition: 'Accepted manuscript, 12 July 2016',
        url: 'https://www.sciencedirect.com/science/article/am/pii/S0045782516308210?via%3Dihub=',
        locator: '§4.1, Figure 4, manuscript pp. 17–18',
        run: { claimId: id, alternate: false },
    };
    let body;
    t.mock.method( globalThis, 'fetch', async () => new Response( body ) );
    function verify( record ) {
        body = JSON.stringify( {
            schema: 1,
            source,
            sourceSha256: sha( source ),
            results: { [ id ]: record },
        } );
        const claim = {
            id,
            section: 'numerical',
            sourceVersion: record.edition,
            sourceUrl: record.url,
            locator: record.locator,
        };
        const evidence = {
            id: 'replay-' + id,
            claimId: id,
            kind: 'numerical',
            status: 'passed',
            widget: 'numerical-replay',
            summary: entry.summary,
            scope: entry.scope,
            command: studyCommand( id ),
            url: studyUrl,
            artifactSha256: sha( body ),
        };
        return readStudies( { claims: [ claim ], evidence: [ evidence ] }, matchesDigest );
    }
    assert.equal( ( await verify( study ) ).results[ id ].grade, 'some' );
    for ( const change of [
        { edition: 'SAND2016-7606J, manuscript dated 25 July 2016' },
        { url: 'https://www.osti.gov/servlets/purl/1297917' },
        { locator: 'Figure 5' },
        { paperSha256: later },
        { grade: 'run' },
    ] ) {
        await assert.rejects( verify( { ...study, ...change } ), /Numerical result mismatch/ );
    }
} );
