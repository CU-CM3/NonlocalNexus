<script setup>
import { computed, inject, watch } from 'vue';
import { communityKey } from '../participation.js';
import { reviewFor } from '../reviews.js';
import CommunityIcon from './CommunityIcon.vue';

const {
    claim,
    section,
    paper,
    source,
    label,
    compact,
    iconOnly,
    reviewOnly,
    allowReview,
    kind,
    field,
} = defineProps( {
    claim: Object,
    section: String,
    paper: Object,
    source: String,
    label: String,
    kind: String,
    field: String,
    compact: Boolean,
    iconOnly: Boolean,
    reviewOnly: Boolean,
    allowReview: { type: Boolean, default: true },
} );
const community = inject( communityKey, null );
const global = computed( () => !claim && !paper && !source && !kind );
const target = computed( () =>
    community && claim && allowReview ? reviewFor( community.targets.value, claim, section ) : null,
);
const reviewLabel = computed( () =>
    compact
        ? 'Review'
        : target.value?.kind === 'lean_fidelity'
          ? 'Review Lean statement'
          : 'Review reproduction',
);
const count = computed( () => {
    if ( !target.value || !community.counts.value ) return null;
    return community.counts.value.get( claim.id ) || 0;
} );
watch(
    target,
    ( current ) => {
        if ( current ) community.loadCounts();
    },
    { immediate: true },
);

function browse( event ) {
    if ( !community.navigate ) return;
    event.preventDefault();
    community.navigate( '#reviews', event.currentTarget );
}
function contribute( event ) {
    community.open( event.currentTarget, {
        claim,
        paperId: claim?.paperId || paper?.id,
        source,
        field,
        kind: source ? 'summary_update' : kind || ( claim || paper ? 'improvement' : '' ),
    } );
}
</script>

<template>
    <div
        v-if="community && ( !reviewOnly || target )"
        class="community-actions"
        :class="{ global, contextual: !global, compact, 'icon-only': iconOnly }"
    >
        <a
            v-if="global"
            class="community-action"
            data-community="review"
            :href="community.navigate ? '#reviews' : './#reviews'"
            :aria-label="iconOnly ? 'Review' : undefined"
            @click.left.exact.stop="browse"
        >
            <CommunityIcon review />
            <template v-if="!iconOnly">Review</template>
        </a>
        <button
            v-else-if="target"
            type="button"
            class="community-action"
            data-community="review"
            aria-haspopup="dialog"
            :title="reviewLabel + ' · ' + claim.id"
            @click="community.open( $event.currentTarget, { fixed: target } )"
        >
            <CommunityIcon review />
            {{ reviewLabel }}
            <span v-if="count !== null" class="review-count">
                {{ count }} {{ count === 1 ? 'review' : 'reviews' }}
            </span>
            <span class="sr-only">· {{ claim.id }}</span>
        </button>
        <button
            v-if="!reviewOnly"
            type="button"
            class="community-action"
            data-community="contribute"
            :aria-label="iconOnly ? 'Contribute' : undefined"
            aria-haspopup="dialog"
            @click="contribute"
        >
            <CommunityIcon />
            <template v-if="!iconOnly">
                {{ label || ( claim && !compact ? 'Improve this result' : 'Contribute' ) }}
            </template>
            <span v-if="claim || paper" class="sr-only">· {{ claim?.id || paper.id }}</span>
        </button>
    </div>
</template>
