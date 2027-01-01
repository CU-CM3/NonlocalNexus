<script setup>
import { computed, inject, onBeforeUnmount, ref, shallowRef, useId, watch } from 'vue';
import {
    communityClient,
    contributionKinds,
    doiHref,
    submission,
    submissionInterval,
} from '../community.js';
import { paperHref } from '../router/index.js';
import { reviewKinds, reviewTargetsKey } from '../reviews.js';
import { researchRevision, researchSource } from '../research.js';
import { proposalFields, summarySources } from '../proposals.js';
import ProposalFields from './ProposalFields.vue';
import ReviewFields from './ReviewFields.vue';

const { library, fixed } = defineProps( {
    library: Object,
    fixed: Object,
} );
const { papers: catalog = [], claims = [] } = library || {};
const reviews = inject( reviewTargetsKey );
const limitId = useId();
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
const emptyDraft = () => ( {
    kind: fixed?.kind || 'paper',
    title: '',
    doi: '',
    notes: '',
    verdict: '',
    scope: 'project',
    field: '',
    papers: [],
    source: '',
    target_id: fixed?.claim.id || '',
} );
const draft = ref( emptyDraft() );
const isPaper = computed( () => draft.value.kind === 'paper' );
const reviewing = computed( () => Object.hasOwn( reviewKinds, draft.value.kind ) );
const review = computed( () => reviewing.value && reviews.value.get( draft.value.target_id ) );
const proposal = computed( () => proposalFields[ draft.value.kind ] );
const notesLabel = computed( () => {
    if ( proposal.value ) return proposal.value.label;
    if ( reviewing.value ) return 'Reasons for your assessment';
    return isPaper.value ? 'Notes (optional)' : 'Notes';
} );
watch(
    () => draft.value.kind,
    ( kind ) => {
        if ( !fixed ) draft.value.target_id = '';
        if ( kind === 'summary' && ![ 'field', 'papers' ].includes( draft.value.scope ) )
            draft.value.scope = 'field';
        error.value = '';
    },
);
watch(
    () => draft.value.target_id,
    () => {
        draft.value.verdict = '';
    },
);
const entries = shallowRef( null );
const sources = computed( () => summarySources( library, entries.value || [] ) );
const next = ref( null );
const targets = computed( () => {
    const byPaper = new Map( catalog.map( ( paper ) => [ paper.id, { paper, results: [] } ] ) );
    for ( const claim of claims ) {
        if ( reviewing.value && reviews.value.get( claim.id )?.kind !== draft.value.kind ) continue;
        byPaper.get( claim.paperId )?.results.push( claim );
    }
    return [ ...byPaper.values() ].filter( ( group ) => !reviewing.value || group.results.length );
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
            community.list( offset, fixed ),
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
    const entry = submission( draft.value, catalog, claims, reviews.value, sources.value );
    error.value = entry.error || '';
    if ( entry.error ) return;
    busy.value = true;
    try {
        await community.submit( entry );
        notice.value = contributionKinds[ draft.value.kind ] + ' submitted for review.';
        draft.value = emptyDraft();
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
    <details
        v-if="community"
        class="community"
        :class="{ 'result-reviews': fixed }"
        @toggle="$event.target.open && load()"
    >
        <summary>{{ fixed ? reviewKinds[ fixed.kind ] + 's' : 'Community contributions' }}</summary>
        <div class="community-grid">
            <section>
                <div class="actions">
                    <h2>{{ fixed ? 'Reader assessments' : 'Community feed' }}</h2>
                    <button type="button" :disabled="busy" @click="load()">Refresh</button>
                </div>
                <p v-if="fixed">
                    These anonymous reviews cover this version only. They do not change the
                    verification badge.
                </p>
                <p v-else>
                    Maintainers approved these suggestions for display. The research catalog and its
                    verification records stay separate.
                </p>
                <p v-if="entries?.length === 0">
                    {{ fixed ? 'No published reviews yet.' : 'No approved suggestions yet.' }}
                </p>
                <article v-for="entry in entries" :key="entry.id">
                    <span>
                        {{ entry.revision ? 'Reader review' : contributionKinds[ entry.kind ] }}
                    </span>
                    <h3>{{ entry.title }}</h3>
                    <a
                        v-if="entry.doi"
                        :href="doiHref( entry.doi )"
                        target="_blank"
                        rel="noopener noreferrer"
                    >
                        {{ entry.doi }}
                    </a>
                    <div v-if="entry.scope">
                        <template v-if="entry.scope === 'project'">Whole project</template>
                        <template v-else-if="entry.field">{{ entry.field }}</template>
                        <template v-for="( id, i ) in entry.ids" :key="id">
                            {{ i ? ' · ' : '' }}
                            <a v-if="sourceLinks.has( id )" :href="sourceLinks.get( id )">{{ id }}</a>
                            <template v-else>{{ id }}</template>
                        </template>
                    </div>
                    <template v-else-if="entry.source">
                        <details v-if="sources.has( entry.source )">
                            <summary>
                                Original · {{ sources.get( entry.source ).group }} ·
                                {{ sources.get( entry.source ).label }}
                            </summary>
                            <p>{{ sources.get( entry.source ).text }}</p>
                        </details>
                        <p v-else-if="entry.source.startsWith( 'post:' )">
                            Community summary · {{ entry.source.slice( 5, 13 ) }}
                        </p>
                        <a
                            v-else
                            :href="researchSource( entry.source.slice( -40 ) )"
                            target="_blank"
                            rel="noopener noreferrer"
                        >
                            Earlier version · {{ entry.source.split( '@' )[ 0 ] }}
                        </a>
                    </template>
                    <div v-else-if="entry.target_id && !fixed">
                        <a
                            v-if="
                                sourceLinks.has( entry.target_id ) &&
                                ( !entry.revision || entry.revision === researchRevision() )
                            "
                            :href="sourceLinks.get( entry.target_id )"
                        >
                            {{ entry.target_id }}
                        </a>
                        <template v-else>{{ entry.target_id }}</template>
                        <template v-if="entry.revision">
                            · {{ reviewKinds[ entry.kind ] }} ·
                            <a
                                :href="researchSource( entry.revision )"
                                target="_blank"
                                rel="noopener noreferrer"
                            >
                                {{
                                    entry.revision === researchRevision()
                                        ? 'Current snapshot'
                                        : 'Other snapshot'
                                }}
                                {{ entry.revision.slice( 0, 12 ) }}
                            </a>
                        </template>
                    </div>
                    <p v-if="entry.notes">{{ entry.notes }}</p>
                </article>
                <button v-if="next" type="button" :disabled="busy" @click="load( next )">
                    Load more
                </button>
            </section>
            <section>
                <h2>{{ fixed ? 'Add your review' : 'Contribute' }}</h2>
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
                    <p :id="limitId">
                        We allow one submission per IP address every
                        {{ submissionInterval }} seconds. All contribution types share this limit.
                    </p>
                    <label v-if="!fixed">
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
                    <ProposalFields
                        v-if="proposal"
                        v-model="draft"
                        :sources="sources"
                        :papers="catalog"
                        :more="!!next"
                        :disabled="busy"
                    />
                    <label v-if="!reviewing">
                        {{
                            isPaper
                                ? 'Paper title'
                                : draft.kind === 'summary_update'
                                  ? 'What changes and why?'
                                  : 'Title'
                        }}
                        <input
                            v-model="draft.title"
                            name="title"
                            required
                            maxlength="300"
                            :disabled="busy"
                        />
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
                    <label
                        v-else-if="
                            !fixed &&
                            ( !proposal ||
                                ( draft.kind !== 'summary_update' && draft.scope === 'result' ) )
                        "
                    >
                        {{
                            reviewing
                                ? 'Result to review'
                                : proposal
                                  ? 'Related result'
                                  : 'Related paper or result'
                        }}
                        <select v-model="draft.target_id" required :disabled="busy">
                            <option disabled value="">
                                {{
                                    reviewing || proposal
                                        ? 'Choose a result'
                                        : 'Choose a paper or result'
                                }}
                            </option>
                            <optgroup
                                v-for="{ paper, results } in targets"
                                :key="paper.id"
                                :label="paper.id"
                            >
                                <option v-if="!reviewing && !proposal" :value="paper.id">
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
                    <ReviewFields
                        v-if="review"
                        :review="review"
                        v-model:verdict="draft.verdict"
                        :disabled="busy"
                    />
                    <label>
                        {{ notesLabel }}
                        <textarea
                            v-model="draft.notes"
                            :placeholder="
                                reviewing
                                    ? 'Cite a passage, assumption, figure or table. Explain what matches or differs.'
                                    : proposal?.hint
                            "
                            :required="!isPaper"
                            maxlength="2000"
                            :rows="proposal ? 6 : 3"
                            :disabled="busy"
                        ></textarea>
                    </label>
                    <button
                        type="submit"
                        class="primary"
                        :disabled="busy || remaining > 0"
                        :aria-describedby="limitId"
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
    cursor: pointer;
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
    color: var(--atlas-ink);
}
.community-grid > section {
    min-width: 0;
}
.result-reviews .community-grid > section:last-child {
    grid-row: 1;
}
.paper-galaxy .result-reviews > summary {
    color: var(--star-accent);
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
form :deep(input:not([type='checkbox'])),
form :deep(select),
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
