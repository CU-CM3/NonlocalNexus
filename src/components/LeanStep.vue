<script setup>
import { computed, inject, nextTick, ref } from 'vue';
import { coreHref, paperProof, declarationKind, scopeDescription, targetProof } from '../core.js';
import { safeExternalUrl } from '../reading.js';
import { marks } from '../verification.js';
import CoreProof from './CoreProof.vue';
import NumericalReplay from './NumericalReplay.vue';
import { interiorId, studies } from '../numerical.js';
import CommunityActions from './CommunityActions.vue';

const { claim, section } = defineProps( {
    claim: { type: Object, required: true },
    section: String,
    actionsAbove: Boolean,
} );
const interiorAvailable = inject( 'interiorAvailable', false );
const numerical = computed( () => ( section ?? claim.section ) === 'numerical' );
const hasStudy = computed( () => numerical.value && Object.hasOwn( studies, claim.id ) );
const core = inject( 'core', null );
const proof = computed( () => targetProof( core, claim.id ) );
const bookmark = inject( 'paperBookmark', null );
const address = new URLSearchParams( location.hash.split( '?' )[ 1 ] );
const request = bookmark ? paperProof( address, section ) : null;
const savedPanel = history.state?.leanPosition;
const resumeName =
    !bookmark &&
    savedPanel?.digest === core?.digest &&
    savedPanel?.url === location.href &&
    savedPanel?.origin === 'inline:' + claim.id
        ? savedPanel.state?.name
        : '';
const matrixDeclaration = inject( 'matrixDeclaration', null );
const memory = inject( 'leanReading' );
const selected = ref(
    [ request, matrixDeclaration?.value, resumeName, memory.get( 'inline:' + claim.id )?.name ].find(
        ( name ) => proof.value?.names.includes( name ),
    ) || '',
);
const shownKind = computed( () => declarationKind( proof.value, selected.value ) );
const replay = ref( null );
const panel = ref( null );
const canReview = computed( () =>
    numerical.value
        ? !!replay.value?.recorded
        : shownKind.value === 'full' && !!panel.value?.atRoot,
);
if ( matrixDeclaration ) matrixDeclaration.value = selected.value;
// A result selection is already the reader's request to see its code.
const expanded = ref( true );

function choose( name ) {
    if ( !proof.value.names.includes( name ) ) return;
    selected.value = name;
    if ( matrixDeclaration ) matrixDeclaration.value = name;
    bookmark?.( { id: claim.id, section }, name );
}
function bookmarkOpenProof() {
    if ( !proof.value ) return;
    panel.value?.showRoot();
    const names = proof.value.names;
    choose( names.includes( selected.value ) ? selected.value : names[ 0 ] );
}
defineExpose( { bookmarkOpenProof, selected, canReview } );

async function toggleProof( event ) {
    // The browser emits an initial toggle for an open details element.
    // Never let that event change a paper URL, steal focus or erase a deep link.
    if ( !event.currentTarget.isConnected || event.currentTarget.open === expanded.value ) return;
    expanded.value = event.currentTarget.open;
    if ( expanded.value ) {
        bookmarkOpenProof();
        await nextTick();
        panel.value?.restore();
    } else {
        panel.value?.remember();
        bookmark?.( { id: claim.id, section }, undefined, true );
    }
}
</script>

<template>
    <CommunityActions
        v-if="!actionsAbove"
        :claim="claim"
        :section="section"
        :allow-review="canReview"
    />
    <NumericalReplay v-if="hasStudy" ref="replay" :key="'study-' + claim.id" :claim="claim" />
    <p v-if="claim.id === interiorId && !interiorAvailable" class="no-lean" role="status">
        The interior experiment file is unavailable or out of date. Reload to check this result.
    </p>
    <!-- Keep explicitly bookmarked declarations reachable without grading the experiment in Lean. -->
    <p v-if="numerical && selected">
        <a :href="coreHref( claim.id, selected )">Open the related mathematical result ↗</a>
    </p>
    <details
        v-if="!numerical && proof"
        class="lean-step release-step"
        :data-lean="claim.id"
        :data-scope="shownKind"
        :open="expanded"
        @toggle="toggleProof"
    >
        <summary>
            <span class="check-tag" :data-check="shownKind">{{ marks[ shownKind ].label }}</span>
            <span class="proof-count">
                Checked code · {{ proof.names.length }}
                {{ proof.names.length === 1 ? 'declaration' : 'declarations' }}
            </span>
        </summary>
        <p class="scope-reminder">{{ scopeDescription( claim, proof, selected ) }}</p>
        <CoreProof
            ref="panel"
            :key="claim.id"
            :claim="claim"
            :declaration="selected"
            embedded
            @choose="choose"
        />
        <p class="cited-edition">
            {{ claim.sourceVersion }} · {{ claim.locator }}
            <a
                v-if="safeExternalUrl( claim.sourceUrl )"
                :href="safeExternalUrl( claim.sourceUrl )"
                target="_blank"
                rel="noopener noreferrer"
            >
                Open cited edition ↗
            </a>
        </p>
    </details>
    <p v-else-if="!numerical && !core" class="no-lean" role="status">
        Lean index unavailable. Reload the page to check this version.
    </p>
    <div v-else-if="!numerical" class="no-lean" :data-unverified="claim.id">
        <strong>Lean · Not verified</strong>
        <p>No checked proof or draft is linked to this result version.</p>
        <a :href="coreHref( claim.id )">View statement and coverage ↗</a>
    </div>
    <CommunityActions
        v-if="canReview && ( numerical ? replay?.open : expanded )"
        :claim="claim"
        :section="section"
        review-only
    />
</template>

<style scoped>
.no-lean {
    font:
        13px/1.55 system-ui,
        sans-serif;
    color: #536262;
    margin: 12px 0;
    padding: 12px 14px;
    border: 1px solid #d1d9de;
    border-radius: 6px;
    overflow-wrap: anywhere;
}
.no-lean p {
    margin: 4px 0;
    font: inherit;
}
.proof-count {
    margin-inline-start: 8px;
    font-size: 13px;
}
.lean-step.release-step .scope-reminder {
    margin: 8px 0;
    font-size: 13px;
}
.lean-step.release-step .cited-edition {
    font-size: 12px;
    color: #536262;
}
.lean-step.release-step .cited-edition a {
    color: #1c5781;
}
.no-lean a {
    color: #255e52;
}
.lean-step.release-step {
    background: #f6faff;
    border-color: #b4cddd;
    padding: 13px 15px;
    text-align: left;
}
.release-step[data-scope='counterexample'] {
    border-color: #d7bdaa;
    background: #fffaf5;
}
.release-step[data-scope='model'],
.release-step[data-scope='experiment'] {
    border-color: #bdcbda;
    background: #f7f9fd;
}
.lean-step {
    scroll-margin-top: 86px;
    min-width: 0;
    margin-block: 14px;
    padding: 9px 13px;
    border: 1px solid #b9cbc3;
    border-radius: 6px;
    background: #f4f8f5;
    color: #203e32;
    overflow-wrap: anywhere;
    font:
        14px/1.55 system-ui,
        sans-serif;
}
.lean-step summary {
    color: #20503f;
    font-weight: 650;
    cursor: pointer;
}
.lean-step p {
    margin-block: 8px;
    color: #253c34;
}
.paper-galaxy .lean-step {
    background: #10283d;
    border-color: var(--star-edge);
    color: var(--star-ink);
}
.paper-galaxy .no-lean {
    color: var(--star-ink, #e5f3ff);
}
.paper-galaxy .lean-step.release-step .cited-edition {
    color: var(--star-ink, #e5f3ff);
}
.paper-galaxy .lean-step.release-step .cited-edition a,
.paper-galaxy .no-lean a {
    color: var(--star-accent, #a3e9ff);
}
.paper-galaxy .lean-step p {
    color: var(--star-ink);
}
.paper-galaxy .lean-step > summary {
    color: var(--star-accent);
}
</style>

<style>
.paper-galaxy .core-proof,
.paper-galaxy .core-proof .return,
.paper-galaxy .core-proof .scope-copy,
.paper-galaxy .core-proof .receipt,
.paper-galaxy .core-proof .dependency-scope {
    color: var(--star-ink, #e5f3ff);
}
.paper-galaxy .core-proof .decl,
.paper-galaxy .core-proof .decl code,
.paper-galaxy .core-proof summary,
.paper-galaxy .core-proof a {
    color: var(--star-accent, #a3e9ff);
}
.paper-galaxy .core-proof .error {
    color: #ffbd9d;
}
.paper-galaxy .core-proof details {
    border-color: var(--star-edge, #597389);
}
.paper-galaxy .core-proof button:not([aria-pressed='true']) {
    color: #214b46;
}
</style>
