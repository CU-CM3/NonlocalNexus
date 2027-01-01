<script setup>
import { computed, inject, onActivated, ref, watch } from 'vue';
import { communityKey } from '../participation.js';
import { reviewFor, reviewKinds } from '../reviews.js';
import { findResults, resultRowsKey } from '../result-search.js';
import { textTitle } from '../reading.js';
import { paperHref } from '../router/index.js';
import CommunityActions from '../components/CommunityActions.vue';

const { targets, counts, failed, loading, loadCounts } = inject( communityKey );
const query = ref( '' );
const kind = ref( '' );
const status = ref( '' );
const batch = 24;
const limit = ref( batch );
const inventory = inject( resultRowsKey ).value.flatMap( ( row ) => {
    const target = reviewFor( targets.value, row.claim, row.section );
    return target ? [ { ...row, kind: target.kind } ] : [];
} );
const kinds = Object.keys( reviewKinds ).map( ( key ) => ( {
    key,
    name: key === 'lean_fidelity' ? 'Lean fidelity' : 'Numerical reproduction',
    count: inventory.filter( ( row ) => row.kind === key ).length,
} ) );
const matches = computed( () => {
    const results = query.value.trim() ? findResults( inventory, { query: query.value } ) : inventory;
    return results.filter( ( row ) => {
        if ( kind.value && kind.value !== row.kind ) return false;
        return !status.value || counts.value?.has( row.claim.id ) === ( status.value === 'reviewed' );
    } );
} );
watch( [ query, kind, status ], () => ( limit.value = batch ) );
watch( failed, ( unavailable ) => {
    if ( unavailable ) status.value = '';
} );
onActivated( () => loadCounts() );

function clear() {
    query.value = kind.value = status.value = '';
}
</script>

<template>
    <section class="review-directory" aria-labelledby="review-heading">
        <h1 id="review-heading" tabindex="-1">Review results</h1>
        <p>Open a result to compare its Lean statement or recorded experiment with the paper.</p>
        <div class="review-filter" role="search" aria-label="Find results to review">
            <label>
                Search results
                <input
                    type="search"
                    v-model="query"
                    placeholder="Try N3 T4, a theorem or an author"
                />
            </label>
            <label>
                Review type
                <select v-model="kind">
                    <option value="">All types ({{ inventory.length }})</option>
                    <option v-for="item in kinds" :key="item.key" :value="item.key">
                        {{ item.name }} ({{ item.count }})
                    </option>
                </select>
            </label>
            <label>
                Published reviews
                <select v-model="status" :disabled="!counts">
                    <option value="">All results</option>
                    <option value="awaiting">Awaiting review</option>
                    <option value="reviewed">Already reviewed</option>
                </select>
            </label>
        </div>
        <div class="result-total">
            <strong aria-live="polite">
                {{ matches.length }} {{ matches.length === 1 ? 'result' : 'results' }}
            </strong>
            <button v-if="kind || query || status" type="button" @click="clear">
                Clear filters
            </button>
            <button type="button" :disabled="loading" @click="loadCounts( true )">
                Refresh counts
            </button>
        </div>
        <p class="scope" role="status">
            <template v-if="failed">
                Review counts unavailable. Refresh to try again. You can still inspect the results.
            </template>
            <template v-else-if="loading">Checking published reviews…</template>
            <template v-else>Counts show published reader reviews for this version only.</template>
        </p>
        <ol v-if="matches.length" class="review-list">
            <li v-for="row in matches.slice( 0, limit )" :key="row.claim.id">
                <div>
                    <div class="reference">
                        <b>
                            {{ row.paper.id }} {{ row.code }} ·
                            {{ row.claim.number || row.claim.id }}
                        </b>
                        {{ row.section === 'theory' ? 'Lean fidelity' : 'Numerical reproduction' }}
                    </div>
                    <a :href="paperHref( row.paper.id, row.claim.id, row.section )">
                        {{ textTitle( row.claim.title ) }}
                    </a>
                    <div class="paper">
                        {{ row.paper.shortTitle || row.paper.title }} · {{ row.paper.year }}
                    </div>
                </div>
                <CommunityActions :claim="row.claim" :section="row.section" review-only compact />
            </li>
        </ol>
        <p v-else>No results match these filters. Try a different search or review type.</p>
        <button v-if="matches.length > limit" type="button" class="more" @click="limit += batch">
            Show {{ Math.min( batch, matches.length - limit ) }} more
        </button>
    </section>
</template>

<style scoped>
.review-directory {
    max-width: 64rem;
    margin: 0 auto;
    color: var(--atlas-ink);
}
.review-directory h1 {
    font-size: clamp(30px, 4vw, 40px);
    margin: 0 0 10px;
}
p {
    margin: 0;
    max-width: 76ch;
    color: var(--atlas-muted);
}
.review-filter {
    display: grid;
    grid-template-columns: minmax(12rem, 1fr) auto auto;
    gap: 16px;
    margin-block: 24px 16px;
    padding: 16px;
    background: var(--soft);
    border-radius: 8px;
    border-left: 4px solid var(--review-fill);
}
label,
.reference,
.paper,
.scope,
button {
    font-size: 14px;
}
label {
    min-width: 0;
    font-weight: 600;
}
input,
select {
    display: block;
    font:
        400 16px/1.4 system-ui,
        sans-serif;
    width: 100%;
    max-width: 100%;
    min-height: 44px;
    padding: 8px 10px;
    margin-top: 4px;
    color: var(--atlas-ink);
    background-color: white;
    border: 1px solid #87939c;
    border-radius: 6px;
}
.result-total,
li,
.reference {
    display: flex;
    align-items: center;
    gap: 12px;
    flex-wrap: wrap;
}
.result-total strong {
    margin-right: auto;
    font-size: 19px;
}
.scope {
    margin: 8px 0 16px;
    max-width: none;
}
ol {
    list-style: none;
    padding: 0;
    margin: 0;
}
li {
    padding: 18px 0;
    border-top: 1px solid var(--line);
}
li > div:first-child {
    min-width: 0;
    flex: 1 1 19rem;
}
.reference {
    color: var(--atlas-muted);
    gap: 4px 12px;
}
b {
    color: var(--atlas-ink);
}
li a {
    display: inline-block;
    margin-block: 3px;
    font:
        21px/1.35 Georgia,
        serif;
    text-decoration-thickness: 1px;
}
.paper {
    color: var(--atlas-muted);
}
.more {
    margin: 16px auto;
    display: block;
    min-height: 44px;
}
@media (max-width: 760px) {
    .review-filter {
        grid-template-columns: 1fr 1fr;
        gap: 10px;
    }
    .review-filter label:first-child {
        grid-column: 1/-1;
    }
}
@media (max-width: 540px) {
    .review-filter {
        grid-template-columns: 1fr;
        margin-block: 14px 10px;
        padding: 12px;
        gap: 7px;
    }
    .result-total {
        gap: 8px;
    }
    li {
        gap: 6px;
        padding: 12px 0;
    }
}
</style>
