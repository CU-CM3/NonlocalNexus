import { rename, writeFile } from 'node:fs/promises';
import { reviewedRelease } from './core.mjs';
import { publicData, readData } from './model.mjs';

const release = reviewedRelease( publicData( await readData() ) );
const destination = new URL( '../lean/release.json', import.meta.url );
const next = new URL( 'release.' + process.pid + '.tmp', destination );
await writeFile( next, JSON.stringify( release, null, 2 ) + '\n', { flag: 'wx' } );
await rename( next, destination );
console.log( 'Locked', Object.keys( release.files ).length, 'files for audit', release.digest );
