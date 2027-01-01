<script setup>
import { computed, inject, nextTick, onBeforeUnmount, onMounted, ref, shallowRef } from 'vue';
import { communityKey } from '../participation.js';
import SearchLink from '../components/SearchLink.vue';
import { emptyFilters, searchHref } from '../search-location.js';
import ExternalChecks from '../components/ExternalChecks.vue';
import CommunityPapers from '../components/CommunityPapers.vue';
import CommunityActions from '../components/CommunityActions.vue';
import { downloadJson } from '../download.js';
import { searchCatalog } from '../catalog.js';
import { paperHref } from '../router/index.js';
import { auditCorpus } from '../discovery.js';
import { safeExternalUrl } from '../reading.js';
import '../assets/catalog.css';

const { data, index } = defineProps( { data: Object, index: Object } );
const community = inject( communityKey, null );
const emit = defineEmits( [ 'open-paper' ] );
const input = ref( null );
const resultsHeading = ref( null );
const filters = defineModel( 'filters', { type: Object, default: () => ( { ...emptyFilters } ) } );
const href = computed( () => searchHref( 'discovery', filters.value ) );
// Search the same verified records as the map, including papers hidden by a filter.
const catalog = data.papers.map(
    ( { id, title, shortTitle, authors, journal, year, keywords = [], doi, url } ) => ( {
        id,
        title,
        shortTitle,
        authors,
        journal,
        year,
        keywords,
        doi,
        url,
    } ),
);
const withChecks = computed( () => catalog.filter( ( paper ) => index.checksFor( paper ).length ) );
const matches = computed( () => {
    const pool = filters.value.checkedOnly ? withChecks.value : catalog;
    return filters.value.query.trim() ? searchCatalog( pool, filters.value.query ) : pool;
} );

function focusSearch() {
    input.value.focus();
    input.value.select();
}
defineExpose( { focusSearch } );

onMounted( () => window.addEventListener( 'pagehide', cancelAudit ) );
onBeforeUnmount( () => {
    window.removeEventListener( 'pagehide', cancelAudit );
    cancelAudit();
} );

function downloadResults() {
    if ( !matches.value.length ) return;
    const results = {
        query: filters.value.query.trim(),
        checkedOnly: filters.value.checkedOnly,
        searchUrl: new URL( href.value, location.href ).href,
        papers: matches.value.map( ( paper ) => {
            const externalChecks = index.checksFor( paper );
            return externalChecks.length ? { ...paper, externalChecks } : paper;
        } ),
    };
    downloadJson( 'nexus-search-results.json', results );
}

// This optional network check uses only the map. It cannot change the catalog search.
const mapPapers = new Map( data.papers.map( ( paper ) => [ paper.id, paper ] ) );
const audit = shallowRef( null );
const checking = ref( false );
const checkStatus = ref( '' );
const checkButton = ref( null );
const cancelButton = ref( null );
let controller;

function cancelAudit() {
    controller?.abort();
}

async function checkCitations() {
    if ( checking.value ) return;
    controller = new AbortController();
    const { signal } = controller;
    checking.value = true;
    let completed = 0;
    checkStatus.value = 'Requesting reference lists from Crossref…';
    try {
        const result = await auditCorpus( {
            papers: data.papers,
            edges: data.edges,
            scope: data.scope,
            signal,
            onEvent() {
                checkStatus.value = `Checked ${++completed} of ${data.papers.length} map papers.`;
            },
        } );
        signal.throwIfAborted();
        audit.value = result;
        checkStatus.value = 'Citation check complete.';
    } catch {
        checkStatus.value = signal.aborted
            ? 'Citation check canceled.'
            : 'Could not complete the citation check. Try again later.';
    } finally {
        const restore = document.activeElement === cancelButton.value;
        checking.value = false;
        controller = null;
        if ( restore ) {
            await nextTick();
            checkButton.value?.focus();
        }
    }
}
</script>

<template>
    <section aria-labelledby="search-title" id="discovery-panel" class="discovery-panel">
        <header class="workflow-intro">
            <h1 id="search-title">Paper search</h1>
            <p id="catalog-scope">
                Search all {{ catalog.length }} papers in Nonlocal Nexus. Select a title to read the
                paper.
            </p>
        </header>
        <form id="discovery-search" role="search" @submit.prevent="resultsHeading.focus()">
            <label for="agent-topic">Search the catalog</label>
            <div class="catalog-search-row">
                <input
                    ref="input"
                    id="agent-topic"
                    type="search"
                    v-model="filters.query"
                    placeholder="Paper ID, title, author, keyword, year, or DOI"
                    autocomplete="off"
                    aria-controls="run-results"
                />
                <button id="run-discovery" type="submit" class="primary">Search</button>
            </div>
            <label v-if="withChecks.length || filters.checkedOnly" class="checks-filter">
                <input type="checkbox" v-model="filters.checkedOnly" />
                With external checks ({{ withChecks.length }})
            </label>
        </form>

        <CommunityPapers v-if="community" />

        <details class="catalog-audit">
            <summary>Check map citations</summary>
            <p>
                This optional check sends map DOIs to Crossref. A missing DOI in Crossref does not
                rule out a citation in the original paper.
            </p>
            <div class="audit-actions">
                <button
                    type="button"
                    id="run-audit"
                    ref="checkButton"
                    @click="checkCitations"
                    :disabled="checking"
                >
                    Check citations
                </button>
                <button
                    v-if="checking"
                    type="button"
                    id="cancel-audit"
                    ref="cancelButton"
                    @click="cancelAudit"
                >
                    Cancel check
                </button>
            </div>
            <p role="status">{{ checkStatus }}</p>
            <template v-if="audit">
                <h3>Last completed check</h3>
                <p>
                    {{ audit.edges.filter( ( edge ) => edge.result === 'matched' ).length }} of
                    {{ audit.edges.length }} citations matched in the retrieved records.
                    {{ audit.errors.length }} requests failed.
                </p>
                <p v-for="error in audit.errors" :key="error.paperId">
                    {{ mapPapers.get( error.paperId ).shortTitle }} · {{ error.message }}
                </p>
                <ul>
                    <li v-for="edge in audit.edges" :key="edge.id">
                        <button type="button" @click="emit( 'open-paper', edge.from )">
                            {{ mapPapers.get( edge.from ).shortTitle }}
                        </button>
                        → {{ mapPapers.get( edge.to ).shortTitle }} ·
                        {{ edge.result === 'matched' ? 'Matched' : 'No metadata match' }}
                        <a :href="safeExternalUrl( edge.source )" target="_blank" rel="noopener">
                            Crossref record
                        </a>
                    </li>
                </ul>
            </template>
        </details>

        <section class="catalog-results" aria-labelledby="run-summary">
            <header class="run-header">
                <h2 ref="resultsHeading" id="run-summary" tabindex="-1" aria-live="polite">
                    {{ matches.length }} {{ matches.length === 1 ? 'paper' : 'papers' }}
                </h2>
                <div class="search-actions">
                    <SearchLink :href="href" />
                    <button
                        type="button"
                        id="download-run"
                        :disabled="!matches.length"
                        @click="downloadResults"
                    >
                        Export search results
                    </button>
                </div>
            </header>
            <div id="run-results">
                <p v-if="!matches.length">
                    No papers match your search. Try fewer terms or clear the search field.
                </p>
                <article v-for="paper in matches" :key="paper.doi" class="catalog-paper">
                    <span class="catalog-year">{{ paper.year }}</span>
                    <div>
                        <h3>
                            <a
                                :href="paperHref( paper.id )"
                                @click.left.exact.prevent="
                                    emit( 'open-paper', paper.id, null, $event.currentTarget )
                                "
                            >
                                {{ paper.id }} · {{ paper.title }}
                            </a>
                        </h3>
                        <p>{{ paper.authors.join( ', ' ) }}</p>
                        <p>{{ paper.journal }}</p>
                        <CommunityActions :paper="paper" label="Improve this paper" compact />
                        <a
                            v-if="safeExternalUrl( paper.url )"
                            :href="safeExternalUrl( paper.url )"
                            target="_blank"
                            rel="noopener"
                        >
                            {{ paper.doi }}
                        </a>
                        <ExternalChecks
                            v-if="index.checksFor( paper ).length"
                            catalog
                            :paper="paper"
                            :checks="index.checksFor( paper )"
                            :sources="index.sources"
                        />
                    </div>
                </article>
            </div>
        </section>
    </section>
</template>
