<script setup>
import { computed, onBeforeUnmount, ref, shallowRef } from 'vue';
import {
    communityClient,
    contributionKinds,
    doiHref,
    submission,
    submissionInterval,
} from '../community.js';
import { paperHref } from '../router/index.js';

const { catalog, claims } = defineProps( { catalog: Array, claims: Array } );
const community = communityClient(
    import.meta.env.VITE_SUPABASE_URL,
    import.meta.env.VITE_SUPABASE_PUBLISHABLE_KEY,
);
const busy = ref( false );
const accepting = ref( null );
const error = ref( '' );
const notice = ref( '' );
const remaining = ref( 0 );
let timer;
onBeforeUnmount( () => clearInterval( timer ) );
const emptyDraft = () => ( { kind: 'paper', title: '', doi: '', notes: '', target_id: '' } );
const draft = ref( emptyDraft() );
const isPaper = computed( () => draft.value.kind === 'paper' );
const entries = shallowRef( null );
const next = ref( null );
const targets = computed( () => {
    const byPaper = new Map( catalog.map( ( paper ) => [ paper.id, { paper, results: [] } ] ) );
    for ( const claim of claims ) byPaper.get( claim.paperId )?.results.push( claim );
    return [ ...byPaper.values() ];
} );
// Links always come from the loaded research release. Keep older IDs readable after a revision.
const sourceLinks = computed(
    () =>
        new Map( [
            ...catalog.map( ( paper ) => [ paper.id, paperHref( paper.id ) ] ),
            ...claims.map( ( claim ) => [ claim.id, paperHref( claim.paperId, claim.id, claim.section ) ] ),
        ] ),
);

// Recalculate from a deadline so a background tab does not extend the wait.
function startCountdown( seconds ) {
    clearInterval( timer );
    const deadline = Date.now() + seconds * 1000;
    remaining.value = seconds;
    timer = setInterval( () => {
        remaining.value = Math.max( 0, Math.ceil( ( deadline - Date.now() ) / 1000 ) );
        if ( !remaining.value ) clearInterval( timer );
    }, 1000 );
}

async function load( offset = 0 ) {
    if ( busy.value ) return;
    busy.value = true;
    error.value = '';
    try {
        const [ page, open ] = await Promise.all( [
            community.list( offset ),
            offset ? accepting.value : community.submissionsOpen().catch( () => null ),
        ] );
        accepting.value = open;
        entries.value = offset ? entries.value.concat( page.items ) : page.items;
        next.value = page.next;
    } catch {
        error.value = 'Could not load community submissions. Select Refresh to try again.';
    } finally {
        busy.value = false;
    }
}

async function submit() {
    if ( busy.value || remaining.value || !accepting.value ) return;
    notice.value = '';
    const entry = submission( draft.value, catalog, claims );
    error.value = entry.error || '';
    if ( entry.error ) return;
    busy.value = true;
    try {
        await community.submit( entry );
        draft.value = emptyDraft();
        notice.value = contributionKinds[ entry.kind ] + ' submitted for review.';
        startCountdown( submissionInterval );
    } catch ( failure ) {
        if ( failure.status === 429 ) {
            startCountdown( failure.retryAfter );
            notice.value =
                'This IP address reached the submission limit. Your draft is still here.';
        } else if ( failure.status === 403 ) {
            accepting.value = false;
            error.value = 'Submissions are unavailable. Refresh to check again.';
        } else if ( failure.status === 409 ) error.value = 'Someone already submitted this DOI.';
        else error.value = 'Could not confirm submission. Your draft is still here.';
    } finally {
        busy.value = false;
    }
}
</script>

<template>
    <details v-if="community" class="community" @toggle="$event.target.open && load()">
        <summary>Community contributions</summary>
        <div class="community-grid">
            <section>
                <div class="actions">
                    <h2>Community feed</h2>
                    <button type="button" :disabled="busy" @click="load()">Refresh</button>
                </div>
                <p>
                    Maintainers approved these suggestions for display. The research catalog and its
                    verification records stay separate.
                </p>
                <p v-if="entries?.length === 0">No approved suggestions yet.</p>
                <article v-for="entry in entries" :key="entry.id">
                    <span>{{ contributionKinds[ entry.kind ] }}</span>
                    <h3>{{ entry.title }}</h3>
                    <a
                        v-if="entry.doi"
                        :href="doiHref( entry.doi )"
                        target="_blank"
                        rel="noopener noreferrer"
                    >
                        {{ entry.doi }}
                    </a>
                    <div v-if="entry.target_id">
                        <a
                            v-if="sourceLinks.has( entry.target_id )"
                            :href="sourceLinks.get( entry.target_id )"
                        >
                            {{ entry.target_id }}
                        </a>
                        <template v-else>{{ entry.target_id }}</template>
                    </div>
                    <p v-if="entry.notes">{{ entry.notes }}</p>
                </article>
                <button v-if="next" type="button" :disabled="busy" @click="load( next )">
                    Load more
                </button>
            </section>
            <section>
                <h2>Contribute</h2>
                <p v-if="accepting === false">
                    Submissions are closed. You can still read approved contributions.
                </p>
                <p v-else-if="accepting === null">
                    <template v-if="!busy && !error">
                        Could not check submission status. Select Refresh to try again.
                    </template>
                </p>
                <form v-else @submit.prevent="submit">
                    <p>
                        Anyone can submit without an account. Maintainers review each contribution
                        before publication. Keep personal information out of your submission.
                    </p>
                    <p id="submission-limit">
                        We allow one submission per IP address every
                        {{ submissionInterval }} seconds. All contribution types share this limit.
                    </p>
                    <label>
                        Contribution type
                        <select v-model="draft.kind" :disabled="busy">
                            <option
                                v-for="( label, kind ) in contributionKinds"
                                :key="kind"
                                :value="kind"
                            >
                                {{ label }}
                            </option>
                        </select>
                    </label>
                    <label>
                        {{ isPaper ? 'Paper title' : 'Title' }}
                        <input v-model="draft.title" required maxlength="300" :disabled="busy" />
                    </label>
                    <label v-if="isPaper">
                        DOI or DOI link
                        <input
                            v-model="draft.doi"
                            placeholder="10.1000/example"
                            required
                            :disabled="busy"
                        />
                    </label>
                    <label v-else>
                        Related paper or result
                        <select v-model="draft.target_id" required :disabled="busy">
                            <option disabled value="">Choose a paper or result</option>
                            <optgroup
                                v-for="{ paper, results } in targets"
                                :key="paper.id"
                                :label="paper.id"
                            >
                                <option :value="paper.id">
                                    {{ paper.id }} · {{ paper.shortTitle || paper.title }}
                                </option>
                                <option
                                    v-for="result in results"
                                    :key="result.id"
                                    :value="result.id"
                                >
                                    {{ result.id }} · {{ result.number || result.section }}
                                </option>
                            </optgroup>
                        </select>
                    </label>
                    <label>
                        {{ isPaper ? 'Notes (optional)' : 'Notes' }}
                        <textarea
                            v-model="draft.notes"
                            :required="!isPaper"
                            maxlength="2000"
                            rows="3"
                            :disabled="busy"
                        ></textarea>
                    </label>
                    <button
                        type="submit"
                        class="primary"
                        :disabled="busy || remaining > 0"
                        aria-describedby="submission-limit"
                    >
                        {{ remaining ? 'Submit again in ' + remaining + 's' : 'Submit for review' }}
                    </button>
                </form>
                <p role="status">{{ busy ? 'Please wait…' : notice }}</p>
                <p v-if="error" role="alert">{{ error }}</p>
            </section>
        </div>
    </details>
</template>

<style scoped>
.community {
    margin-block: 14px;
    font-size: 14px;
    line-height: 1.5;
    color: var(--atlas-muted);
    overflow-wrap: anywhere;
}
summary {
    width: fit-content;
    font-weight: 600;
    padding-block: 6px;
}
.community-grid {
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(min(100%, 20rem), 1fr));
    gap: var(--section-gap);
    background: #f5faf8;
    border: 1px solid #bad1ca;
    border-radius: 10px;
    padding: var(--panel-inset);
}
h2,
h3 {
    color: var(--atlas-ink);
    font:
        500 21px/1.3 Georgia,
        serif;
    margin: 0;
}
h3 {
    font-size: 18px;
}
p {
    margin: 0.65rem 0;
}
.actions {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: var(--control-gap);
    margin-block: 0.5rem;
}
.actions > :first-child {
    margin-right: auto;
}
article {
    border-top: 1px solid var(--line);
    padding-block: 12px;
}
article span {
    text-transform: capitalize;
    color: var(--green);
}
article p {
    white-space: pre-wrap;
}
input,
select,
textarea {
    display: block;
    width: 100%;
    font: inherit;
    font-size: 16px;
    font-weight: 400;
    color: var(--atlas-ink);
    padding: 9px 11px;
    border: 1px solid #bdcdc3;
    border-radius: 6px;
    margin-block: 4px 10px;
}
textarea {
    resize: vertical;
}
textarea:focus-visible {
    outline: 2px solid var(--focus);
    outline-offset: 3px;
}
[role='alert'] {
    color: #963826;
}
</style>
