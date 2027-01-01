import { createApp } from 'vue';
import App from './App.vue';
import { matchesDigest, loadResearch } from './research.js';
import { validIndex } from './core.js';
import {
    registerStudies,
    checkInterior,
    isInteriorRecord,
    isStudyRecord,
    readStudies,
} from './numerical.js';
import ViewUnavailable from './components/ViewUnavailable.vue';
import './assets/main.css';
import './assets/interactive.css';
import './assets/reading.css';
import './assets/network.css';
import './assets/article.css';
import './assets/community-highlights.css';
import './assets/community-actions.css';

async function start() {
    const isLibrary = new URLSearchParams( location.search ).has( 'lean' );
    const local = [ 'localhost', '127.0.0.1', '[::1]' ].includes( location.hostname );
    const data = await loadResearch( local ? location.origin + '/__research/' : undefined );
    registerStudies( data.studies );
    if ( !validIndex( data ) ) {
        if ( isLibrary ) {
            createApp( ViewUnavailable, {
                name: 'Lean library',
                help: 'The Lean index is missing or belongs to another release. Reload this page.',
                home: true,
            } ).mount( '#app' );
            return;
        }
        data.core = null;
        data.evidence = ( data.evidence || [] ).filter(
            ( item ) => item.kind !== 'formal' && item.kind !== 'numerical',
        );
    }
    let replications = null;
    let interiorAvailable = false;
    if ( !isLibrary && data.core ) {
        [ replications, interiorAvailable ] = await Promise.all( [
            readStudies( data, matchesDigest ).catch( () => null ),
            checkInterior( data, matchesDigest ).catch( () => false ),
        ] );
        data.evidence = data.evidence.filter(
            ( e ) =>
                ( replications || !isStudyRecord( e ) ) && ( interiorAvailable || !isInteriorRecord( e ) ),
        );
    }
    const Page = isLibrary ? ( await import( './views/CoreLibrary.vue' ) ).default : App;
    createApp( Page, { data } )
        .provide( 'core', data.core )
        .provide( 'coreClaims', new Map( data.claims.map( ( claim ) => [ claim.id, claim ] ) ) )
        .provide( 'leanReading', new Map() )
        .provide( 'replications', replications )
        .provide( 'interiorAvailable', interiorAvailable )
        .provide( 'replayReading', new Map() )
        .mount( '#app' );
}

start().catch( ( error ) => {
    createApp( ViewUnavailable, {
        name: 'paper map',
        help: globalThis.crypto?.subtle
            ? 'Check your connection and reload the research snapshot.'
            : 'Open Nonlocal Nexus over HTTPS to verify the research files.',
    } ).mount( '#app' );
    console.error( error );
} );
