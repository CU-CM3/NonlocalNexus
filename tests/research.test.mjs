import assert from 'node:assert/strict';
import test from 'node:test';
import { readFileSync } from 'node:fs';
import { hash } from '../lean/scripts/records.mjs';
import { validate, readData } from '../scripts/model.mjs';
import { studies, studyFile, isStudyRecord, recordedStudy } from '../numerical/studies.js';
import { runStudy } from '../numerical/replications.js';

const data = JSON.parse( readFileSync( 'data/public.json' ) );
test( 'The public collection reflects the source and the exact Lean snapshot', async () => {
    const source = await readData();
    validate( data );
    assert.deepEqual( source.papers.map( ( p ) => p.id ), data.papers.map( ( p ) => p.id ) );
    assert.deepEqual( source.claims.map( ( c ) => c.id ), data.claims.map( ( c ) => c.id ) );
    assert.equal( hash( readFileSync( 'data/core.json' ) ), data.core.catalogSha256 );
    assert.equal( hash( readFileSync( 'data/NonLocalLib.zip' ) ), data.core.archiveSha256 );
} );

test( 'Each reviewed numerical example replays and exposes a reproducible command', () => {
    const body = readFileSync( studyFile );
    const stored = JSON.parse( body );
    const evidence = data.evidence.filter( isStudyRecord );
    assert.equal( hash( stored.source ), stored.sourceSha256 );
    assert.deepEqual( Object.keys( stored.results ).sort(), Object.keys( studies ).sort() );
    assert.equal( evidence.length, Object.keys( studies ).length );
    for ( const e of evidence ) {
        const id = e.claimId;
        assert.equal( recordedStudy( e )?.grade, stored.results[ id ].grade );
        assert.equal( hash( body ), e.artifactSha256 );
        assert.deepEqual( runStudy( id ), stored.results[ id ].run );
        assert.equal( runStudy( id, true ).alternate, true );
    }
    assert.throws( () => runStudy( 'unknown' ), /Unknown numerical case/ );
} );
