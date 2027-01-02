<script setup>
import {
    computed,
    nextTick,
    onActivated,
    onBeforeUnmount,
    onDeactivated,
    onMounted,
    ref,
    shallowReactive,
    shallowRef,
    watch,
} from 'vue';
import ArticleBar from '../components/ArticleBar.vue';
import PaperBody from '../components/PaperBody.vue';
import PaperContents from '../components/PaperContents.vue';
import PaperContext from '../components/PaperContext.vue';
import { paperGroupName } from '../paper-groups.js';
import { paperHref, readerHref } from '../router/index.js';

const { data, index, start, origin } = defineProps( {
    data: Object,
    index: Object,
    start: String,
    origin: String,
} );
defineEmits( [ 'return' ] );
const papers = data.papers;
const findPaper = ( id ) => papers.findIndex( ( paper ) => paper.id === id );
const selections = shallowReactive( new Map() );
// The picker needs only the catalog. Resolve results and build article bodies
// for the requested paper and its neighbors, even on a jump to the last paper.
function readPage( i ) {
    const paper = papers[ i ];
    const page = index.resolve( paperHref( paper.id ) );
    const selection = selections.get( paper.id );
    if ( selection ) {
        page.claimId = selection.id;
        page.claimSection = selection.section;
    }
    return { i, page };
}
function pagesAround( i ) {
    const size = Math.min( 3, papers.length );
    const first = Math.max( 0, Math.min( i - 1, papers.length - size ) );
    return Array.from( { length: size }, ( _, offset ) => readPage( first + offset ) );
}
const active = ref( findPaper( start ) );
const pages = shallowRef( pagesAround( active.value ) );
const first = computed( () => pages.value[ 0 ].i );
const last = computed( () => pages.value.at( -1 ).i );
const current = computed( () => pages.value[ active.value - first.value ].page );
const atEnd = () => last.value === papers.length - 1;
const prefix = ( i ) => 'reader-' + i + '-';
const stream = ref( null );
const contents = ref( null );
const context = ref( null );
const smallScreen = matchMedia( '(max-width: 1080px)' );
const compact = ref( smallScreen.matches );
const playing = ref( false );
let listeners;
let viewportWidth;
let frame;
let motion;
let position;

function bookmark() {
    const { paper } = current.value;
    document.title = paper.shortTitle + ' · All papers · ' + data.title;
    // Keep one history entry for the entire reading session.
    const href = readerHref( paper.id );
    if ( location.hash !== href ) history.replaceState( history.state, '', href );
}

function focusPaper( i ) {
    if ( i === active.value || !listeners ) return;
    active.value = i;
    bookmark();
}

const readingLine = () => Math.min( 420, window.innerHeight * 0.42 );

function focusControl( i, event ) {
    if ( active.value === i ) return;
    // Tab can land on the very first or last link. Align it with the same line
    // that determines which article owns the side panels after scrolling.
    if ( event.target.matches( ':focus-visible' ) ) {
        const box = event.target.getBoundingClientRect();
        window.scrollBy( 0, box.top + box.height / 2 - readingLine() );
    }
    focusPaper( i );
}

async function goTo( i, focus = false ) {
    if ( i < 0 || i >= papers.length ) return;
    const outside = i < first.value || i > last.value;
    if ( outside ) pages.value = pagesAround( i );
    focusPaper( i );
    if ( outside ) await nextTick();
    if ( !listeners || active.value !== i ) return;
    const article = stream.value.children[ i - first.value ];
    if ( focus ) article.querySelector( 'h1' ).focus( { preventScroll: true } );
    article.scrollIntoView( { block: 'start' } );
}

function appendPaper() {
    if ( !atEnd() ) pages.value = [ ...pages.value, readPage( last.value + 1 ) ];
}

async function prependPaper() {
    // Keep the same line of text under the reader's eyes when scrolling
    // back from a bookmark. Some browsers already anchor the heading.
    const heading = stream.value.querySelector( 'h1' );
    const top = heading.getBoundingClientRect().top;
    pages.value = [ readPage( first.value - 1 ), ...pages.value ];
    await nextTick();
    if ( listeners && heading.isConnected )
        window.scrollBy( 0, heading.getBoundingClientRect().top - top );
}

// The paper crossing the upper part of the reading area owns both side panels.
// Check only a few article positions even when the reader contains many papers.
function followScroll() {
    frame = null;
    if ( contents.value.open || context.value.open ) return;
    const articles = stream.value.children;
    const line = readingLine();
    let low = 0;
    let high = articles.length;
    while ( low + 1 < high ) {
        const mid = Math.floor( ( low + high ) / 2 );
        if ( articles[ mid ].getBoundingClientRect().top <= line ) low = mid;
        else high = mid;
    }
    // A width change can reflow many preceding papers. Keep the same paper in view.
    const resized = viewportWidth !== window.innerWidth;
    viewportWidth = window.innerWidth;
    const i = first.value + low;
    if ( resized && active.value !== i ) return goTo( active.value );
    focusPaper( i );
    // Start the next article while the current one is still on screen.
    if ( i === last.value || stream.value.getBoundingClientRect().bottom < window.innerHeight * 1.5 )
        appendPaper();
    if ( low === 0 && first.value > 0 ) prependPaper();
}
function scheduleFocus() {
    if ( !frame ) frame = requestAnimationFrame( followScroll );
}

function jump( section ) {
    if ( compact.value ) contents.value.close();
    if ( section === 'overview' ) return goTo( active.value, true );
    if ( section === 'citations' ) {
        if ( compact.value ) context.value.showModal();
        const citations = context.value.querySelector( '#citations' );
        citations.querySelector( 'h2' ).focus( { preventScroll: true } );
        citations.scrollIntoView( { block: 'nearest' } );
        return;
    }
    const target = document.getElementById( prefix( active.value ) + section );
    const heading = target.querySelector( 'h2' );
    heading.focus( { preventScroll: true } );
    // Center the heading so a short final section stays in the active paper.
    heading.scrollIntoView( { block: 'center' } );
}

function pause() {
    cancelAnimationFrame( motion );
    playing.value = false;
}
async function toggleScroll() {
    if ( playing.value ) return pause();
    if ( window.scrollY + window.innerHeight >= document.documentElement.scrollHeight - 1 ) {
        if ( atEnd() ) await goTo( 0 );
        else appendPaper();
    }
    playing.value = true;
    let y = window.scrollY;
    let last = performance.now();
    function advance( now ) {
        y += Math.min( now - last, 100 ) * 0.032;
        last = now;
        window.scrollTo( 0, y );
        if ( y + window.innerHeight >= document.documentElement.scrollHeight ) {
            if ( atEnd() ) return pause();
            appendPaper();
        }
        motion = requestAnimationFrame( advance );
    }
    motion = requestAnimationFrame( advance );
}
function interrupt( event ) {
    if ( !playing.value ) return;
    if ( event.target.closest?.( '.reader-play' ) && event.type === 'pointerdown' ) return;
    if ( event.target.closest?.( '.reader-play' ) && [ 'Enter', ' ' ].includes( event.key ) ) return;
    pause();
}

function remember() {
    position = { y: window.scrollY, target: document.activeElement };
    pause();
}
defineExpose( { remember } );

function activate() {
    if ( listeners ) return;
    listeners = new AbortController();
    const { signal } = listeners;
    compact.value = smallScreen.matches;
    viewportWidth = window.innerWidth;
    smallScreen.addEventListener( 'change', ( event ) => ( compact.value = event.matches ), { signal } );
    window.addEventListener( 'scroll', scheduleFocus, { signal, passive: true } );
    window.addEventListener( 'resize', scheduleFocus, { signal } );
    for ( const type of [ 'wheel', 'pointerdown', 'keydown', 'visibilitychange' ] )
        document.addEventListener( type, interrupt, { signal, passive: true, capture: true } );
    if ( position ) {
        window.scrollTo( 0, position.y );
        if ( position.target?.isConnected ) position.target.focus( { preventScroll: true } );
        position = null;
    } else goTo( active.value, true );
    bookmark();
}
function deactivate() {
    pause();
    listeners?.abort();
    listeners = null;
    cancelAnimationFrame( frame );
    frame = null;
    contents.value?.close?.();
    context.value?.close?.();
}
onMounted( activate );
onActivated( activate );
onDeactivated( deactivate );
onBeforeUnmount( deactivate );
watch(
    () => start,
    async ( id ) => {
        await nextTick();
        if ( listeners && id !== current.value.paper.id ) goTo( findPaper( id ), true );
    },
);
</script>

<template>
    <ArticleBar class="reader-bar" :origin="origin" :title="data.title" @return="$emit( 'return' )">
        <div class="reader-controls" role="group" aria-label="Continuous reading">
            <button
                type="button"
                aria-label="Previous paper"
                title="Previous paper"
                :disabled="active === 0"
                @click="goTo( active - 1 )"
            >
                <svg viewBox="0 0 24 24" aria-hidden="true"><path d="M12 20V4m-7 7 7-7 7 7" /></svg>
            </button>
            <label class="paper-picker">
                <span>{{ active + 1 }} of {{ papers.length }}</span>
                <b>{{ ( compact && current.paper.mapLabel ) || current.paper.shortTitle }}</b>
                <svg viewBox="0 0 24 24" aria-hidden="true"><path d="m6 9 6 6 6-6" /></svg>
                <select
                    aria-label="Jump to paper"
                    :value="active"
                    @change="goTo( Number( $event.target.value ) )"
                >
                    <option v-for="( paper, i ) in papers" v-once :key="paper.id" :value="i">
                        {{ i + 1 }} · {{ paper.shortTitle }} · {{ paper.year }}
                    </option>
                </select>
            </label>
            <button
                type="button"
                aria-label="Next paper"
                title="Next paper"
                :disabled="active === papers.length - 1"
                @click="goTo( active + 1 )"
            >
                <svg viewBox="0 0 24 24" aria-hidden="true"><path d="M12 4v16m-7-7 7 7 7-7" /></svg>
            </button>
            <button
                class="reader-play"
                type="button"
                :aria-pressed="playing"
                :aria-label="playing ? 'Pause auto-scroll' : 'Auto-scroll'"
                :title="playing ? 'Pause auto-scroll' : 'Auto-scroll'"
                @click="toggleScroll"
            >
                <svg viewBox="0 0 24 24" aria-hidden="true">
                    <path v-if="playing" d="M8 5v14m8-14v14" stroke-width="3" />
                    <path v-else d="M6 4v16l13-8Z" />
                </svg>
                <span>{{ playing ? 'Pause' : 'Auto-scroll' }}</span>
            </button>
        </div>
        <div v-if="compact" class="reader-links">
            <button type="button" aria-haspopup="dialog" @click="contents.showModal()">
                Contents
            </button>
            <button type="button" aria-haspopup="dialog" @click="context.showModal()">
                Publication &amp; citations
            </button>
        </div>
    </ArticleBar>
    <main class="article-layout reader-layout" aria-label="All papers">
        <component
            :is="compact ? 'dialog' : 'div'"
            ref="contents"
            class="reader-pane"
            aria-label="Paper contents and checks"
        >
            <form v-if="compact" method="dialog">
                <strong>Contents</strong>
                <button>Close</button>
            </form>
            <PaperContents
                :key="current.paper.id"
                :page="current"
                :index="index"
                :prefix="prefix( active )"
                @jump="jump"
            />
        </component>
        <div ref="stream" class="paper-stream">
            <article
                v-for="{ page, i } in pages"
                :key="page.paper.id"
                class="paper-article"
                :data-tone="index.tones.get( paperGroupName( page.paper ) )"
                :data-reader-paper="page.paper.id"
                :aria-current="active === i ? 'true' : undefined"
                :aria-labelledby="prefix( i ) + 'title'"
                @click="focusPaper( i )"
                @focusin="focusControl( i, $event )"
            >
                <PaperBody
                    :page="page"
                    :index="index"
                    :prefix="prefix( i )"
                    @select="selections.set( page.paper.id, $event )"
                />
            </article>
        </div>
        <component
            :is="compact ? 'dialog' : 'div'"
            ref="context"
            class="reader-pane"
            aria-label="Publication and citations"
        >
            <form v-if="compact" method="dialog">
                <strong>{{ current.paper.shortTitle }}</strong>
                <button>Close</button>
            </form>
            <KeepAlive>
                <PaperContext
                    :key="current.paper.id"
                    lazy
                    :page="current"
                    :index="index"
                    :selection="selections.get( current.paper.id )"
                />
            </KeepAlive>
        </component>
    </main>
</template>

<style src="../assets/reader.css"></style>
