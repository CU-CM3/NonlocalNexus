import assert from 'node:assert/strict';
import { mkdir, readdir, readFile, writeFile } from 'node:fs/promises';
import { hash } from '../lean/scripts/records.mjs';
import { publicData, readData, validate } from './model.mjs';
import { readExternalChecks } from './external-checks.mjs';
import { coreBundle, catalogName, archiveName } from './core.mjs';
import { replayBundle } from './replications.mjs';
import { studies, studyFile } from '../numerical/studies.js';

// Compute all artifacts before writing any files. Keep the same allowlist for CI.
const atlas = publicData( await readData() );
const bundle = coreBundle( atlas );
const replays = replayBundle( atlas );
atlas.evidence.push( ...bundle.evidence, ...replays.evidence );
validate( atlas );
atlas.core = bundle.index;
atlas.externalChecks = await readExternalChecks( atlas.papers );
atlas.studies = studies;
const files = new Map( [
    [ catalogName, bundle.catalog ],
    [ archiveName, bundle.archive ],
    [ studyFile, replays.body ],
    [ 'data/public.json', JSON.stringify( atlas, null, 2 ) + '\n' ],
] );
const experiment = 'data/experiment.json';
const references = atlas.evidence.filter( ( r ) => r.url === './' + experiment );
if ( references.length ) {
    const bytes = await readFile( 'records/experiment.json' );
    for ( const r of references ) assert.equal( hash( bytes ), r.artifactSha256, r.id );
    files.set( experiment, bytes );
}

const check = process.argv.includes( '--check' );
await mkdir( 'data', { recursive: true } );
for ( const [ path, body ] of files ) {
    assert.doesNotMatch( body.toString(), /GIT_GUIDE|PRIVATE_CANARY|[A-Z]:[\\/]+Users[\\/]|file:\/\/(?=\/*[^/"'`\s])|sk-proj-[A-Za-z0-9]/i, path );
    if ( check ) assert.equal( hash( await readFile( path ) ), hash( body ), 'Run npm run export for ' + path );
    else await writeFile( path, body );
}
assert.deepEqual( ( await readdir( 'data' ) ).sort(), Array.from( files.keys(), ( file ) => file.slice( 5 ) ).sort() );
console.log( check ? 'Verified' : 'Exported', atlas.papers.length, 'papers and', atlas.claims.length, 'claims.' );
