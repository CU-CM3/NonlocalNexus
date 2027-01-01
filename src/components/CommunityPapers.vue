<script setup>
import { computed, inject, nextTick, onMounted, ref, shallowRef, useId, watch } from 'vue';
import { contributionKinds, doiHref, submission, submissionInterval } from '../community.js';
import { paperHref } from '../router/index.js';
import { reviewKinds } from '../reviews.js';
import { communityKey } from '../participation.js';
import CommunityIcon from './CommunityIcon.vue';
import { researchRevision, researchSource } from '../research.js';
import { proposalFields, summarySources } from '../proposals.js';
import ProposalFields from './ProposalFields.vue';
import ReviewFields from './ReviewFields.vue';

const { context, fixed } = defineProps( {
    context: Object,
    fixed: Object,
} );
const {
    client: community,
    targets: reviews,
    library,
    remaining,
    startCountdown,
    loadCounts,
    navigate,
} = inject( communityKey );
const { papers: catalog, claims } = library;
const limitId = useId();
const busy = ref( false );
const accepting = ref( null );
const error = ref( '' );
const notice = ref( '' );
const feedback = ref( null );
const typeField = ref( null );
const categories = [
    [ 'Add research', [ 'paper', 'theorem', 'numerical' ] ],
    [ 'Improve the catalog', [ 'correction', 'improvement', 'comment' ] ],
    [ 'Share a perspective', [ 'direction', 'summary', 'summary_update' ] ],
];
const kinds = context
    ? Object.fromEntries( Object.entries( contributionKinds ).filter( ( [ key ] ) => !reviewKinds[ key ] ) )
    : contributionKinds;
async function choose( kind ) {
    draft.value.kind = kind;
    await nextTick();
    typeField.value?.focus();
}
const targetId = context?.claim?.id || context?.paperId || '';
const emptyDraft = () => ( {
    kind: fixed?.kind ?? context?.kind ?? 'paper',
    title: '',
    doi: '',
    notes: '',
    verdict: '',
    scope: context?.claim
        ? 'result'
        : context?.paperId
          ? 'papers'
          : context?.field
            ? 'field'
            : 'project',
    field: context?.field || '',
    papers: context?.paperId ? [ context.paperId ] : [],
    source: context?.source ? context.source + '@' + researchRevision() : '',
    target_id: fixed?.claim.id || targetId,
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
        if ( !fixed ) draft.value.target_id = reviewing.value ? '' : targetId;
        if ( kind === 'summary' && ![ 'field', 'papers' ].includes( draft.value.scope ) )
            draft.value.scope = context?.paperId ? 'papers' : 'field';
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
const readerBase = navigate ? '' : './';
const sourceLinks = computed(
    () =>
        new Map( [
            ...catalog.map( ( paper ) => [ paper.id, readerBase + paperHref( paper.id ) ] ),
            ...claims.map( ( claim ) => [
                claim.id,
                readerBase + paperHref( claim.paperId, claim.id, claim.section ),
            ] ),
        ] ),
);

onMounted( () => {
    if ( context ) load();
} );

function refresh() {
    load();
    if ( reviewing.value ) loadCounts( true );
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
        await nextTick();
        feedback.value?.scrollIntoView( { block: 'nearest' } );
    }
}
</script>

<template>
    <component
        :is="context ? 'div' : 'details'"
        class="community"
        :class="{ 'result-reviews': fixed }"
        :data-community="reviewing ? 'review' : 'contribute'"
        @toggle.self="$event.target.open && load()"
    >
        <summary v-if="!context" class="community-action" data-community="contribute">
            <CommunityIcon />
            Community contributions
            <svg
                aria-hidden="true"
                width="16"
                height="16"
                viewBox="0 0 16 16"
                stroke="currentColor"
                fill="none"
                stroke-width="2"
            >
                <path d="m3 6 5 5 5-5" />
            </svg>
        </summary>
        <div class="community-grid">
            <section>
                <h2>
                    {{
                        fixed
                            ? 'Add your review'
                            : !draft.kind
                              ? 'What would you like to share?'
                              : context
                                ? 'Your contribution'
                                : 'Contribute'
                    }}
                </h2>
                <p
                    v-if="
                        context?.claim &&
                        draft.target_id === context.claim.id &&
                        !isPaper &&
                        !proposal
                    "
                    class="context-title"
                >
                    {{ context.claim.id }} · {{ context.claim.number }}
                </p>
                <p v-if="accepting === false">
                    Submissions are closed. You can still read approved contributions.
                </p>
                <p v-else-if="accepting === null && !busy">
                    <template v-if="!error">
                        Could not check submission status. Select Refresh to try again.
                    </template>
                </p>
                <div v-else-if="!draft.kind" class="contribution-options">
                    <p class="privacy">Choose a type to start. No account needed.</p>
                    <div v-for="[ heading, options ] in categories" :key="heading">
                        <h3>{{ heading }}</h3>
                        <button
                            v-for="option in options"
                            :key="option"
                            type="button"
                            :disabled="busy"
                            @click="choose( option )"
                        >
                            {{ contributionKinds[ option ] }}
                            <span aria-hidden="true">→</span>
                        </button>
                    </div>
                </div>
                <form v-else @submit.prevent="submit">
                    <p :id="limitId" class="privacy">
                        No account needed. Keep personal details private. Maintainers check each
                        submission before publication. One submission per IP address every
                        {{ submissionInterval }} seconds.
                    </p>
                    <label v-if="!fixed">
                        Contribution type
                        <select ref="typeField" v-model="draft.kind" :disabled="busy">
                            <option v-for="( label, kind ) in kinds" :key="kind" :value="kind">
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
                        class="community-action"
                        :data-community="reviewing ? 'review' : 'contribute'"
                        :disabled="busy || remaining > 0"
                        :aria-describedby="limitId"
                    >
                        <CommunityIcon :review="reviewing" />
                        {{ remaining ? 'Submit again in ' + remaining + 's' : 'Submit for review' }}
                    </button>
                </form>
                <div ref="feedback">
                    <p role="status" :class="{ notice: notice && !busy }">
                        {{ busy ? 'Please wait…' : notice }}
                    </p>
                    <p v-if="error" role="alert">{{ error }}</p>
                </div>
            </section>
            <section>
                <div class="actions">
                    <h2>{{ fixed ? 'Reader assessments' : 'Community feed' }}</h2>
                    <button type="button" :disabled="busy" @click="refresh">Refresh</button>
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
                    <button
                        v-if="
                            entry.kind === 'summary' && sources.has( 'post:' + entry.id ) && accepting
                        "
                        type="button"
                        class="community-action"
                        data-community="contribute"
                        :disabled="busy"
                        @click="
                            draft.source = 'post:' + entry.id;
                            choose( 'summary_update' );
                        "
                    >
                        <CommunityIcon />
                        Update summary
                    </button>
                </article>
                <button v-if="next" type="button" :disabled="busy" @click="load( next )">
                    Load more
                </button>
            </section>
        </div>
    </component>
</template>

<style scoped>
.community {
    font-size: 15px;
    line-height: 1.5;
    color: var(--atlas-ink);
    overflow-wrap: anywhere;
    text-align: left;
}
details.community {
    margin-block: 18px;
}
.community > summary {
    list-style: none;
    width: fit-content;
}
.community > summary::-webkit-details-marker {
    display: none;
}
.community[open] > summary svg:last-child {
    transform: rotate(180deg);
}
.community-grid {
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(min(100%, 22rem), 1fr));
    gap: var(--section-gap);
    padding: var(--panel-inset);
    background: white;
    color: var(--atlas-ink);
}
details .community-grid {
    margin-top: 12px;
    border: 1px solid var(--line);
    border-radius: 10px;
}
.community-grid > section {
    min-width: 0;
}
.community-grid > section:last-child {
    align-self: start;
    background: var(--soft);
    border-radius: 10px;
    padding: 15px;
}
label {
    display: block;
    font-weight: 600;
}
.privacy {
    font-size: 14px;
    color: var(--atlas-muted);
}
.notice {
    padding: 9px;
    border-left: 4px solid var(--action-edge);
    background: color-mix(in srgb, var(--action-fill) 12%, white);
    font-weight: 600;
}
.context-title {
    color: var(--action-edge);
    font-weight: 600;
}
.contribution-options h3 {
    margin: 16px 0 4px;
    color: var(--atlas-muted);
    font:
        600 14px/1.5 system-ui,
        sans-serif;
}
.contribution-options button {
    width: 100%;
    display: flex;
    align-items: center;
    justify-content: space-between;
    text-align: left;
    min-height: 42px;
    margin-top: 5px;
    color: var(--contribute-fill);
    border-color: color-mix(in srgb, var(--contribute-fill) 40%, white);
    font-weight: 600;
}
.contribution-options button:hover {
    background: color-mix(in srgb, var(--contribute-fill) 9%, white);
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
    margin-bottom: 0.5rem;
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
    margin-block: 5px 13px;
    max-width: 100%;
    background-color: white;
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
