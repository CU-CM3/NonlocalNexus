<script setup>
import { computed } from 'vue';
import { safeExternalUrl, textTitle } from '../reading.js';
import { reviewOptions } from '../reviews.js';

const { review, disabled } = defineProps( {
    review: { type: Object, required: true },
    disabled: Boolean,
} );
const verdict = defineModel( 'verdict', { type: String, required: true } );
const lean = computed( () => review.kind === 'lean_fidelity' );
const paperUrl = computed( () => safeExternalUrl( review.claim.sourceUrl ) );
const codeUrl = computed( () => safeExternalUrl( review.codeUrl ) );
</script>

<template>
    <div class="review-fields">
        <p class="result">
            <strong>{{ review.claim.number || review.claim.id }}</strong>
            {{ textTitle( review.claim.title ) }}
        </p>
        <p>{{ review.claim.sourceVersion }} · {{ review.claim.locator }}</p>
        <p class="sources">
            <a v-if="paperUrl" :href="paperUrl" target="_blank" rel="noopener noreferrer">
                Cited paper ↗
            </a>
            <a v-if="codeUrl" :href="codeUrl" target="_blank" rel="noopener noreferrer">
                {{ lean ? 'Lean source' : 'Numerical code' }} ↗
            </a>
            <code :title="review.revision">{{ review.revision.slice( 0, 12 ) }}</code>
        </p>
        <p v-if="lean">
            <code>{{ review.primary }}</code>
        </p>
        <p v-if="review.scope">{{ review.scope }}</p>
        <p v-if="lean && review.claim.extractionStatus === 'repaired_statement'" class="caution">
            <strong>Revised statement.</strong>
            Check which assumptions changed from the original theorem.
        </p>
        <p v-if="!lean && review.partial" class="caution">
            <strong>Partial reproduction.</strong>
            Check which parts of the experiment the code covers.
        </p>
        <p v-if="!lean">
            Compare the recorded run with the paper. Exclude exploratory runs. Exact values may
            differ.
        </p>
        <label>
            <template v-if="lean">
                Does the primary Lean statement match the hypotheses and conclusion of the original
                theorem?
            </template>
            <template v-else>
                Does the code reproduce the main idea of the original numerical experiment?
            </template>
            <select v-model="verdict" required :disabled="disabled">
                <option disabled value="">Select a verdict</option>
                <option
                    v-for="( label, value ) in reviewOptions[ review.kind ]"
                    :key="value"
                    :value="value"
                >
                    {{ label }}
                </option>
            </select>
        </label>
    </div>
</template>

<style scoped>
.review-fields {
    min-width: 0;
    margin-block: 14px;
    overflow-wrap: anywhere;
}
p {
    margin: 6px 0;
}
.result,
label {
    color: var(--atlas-ink);
}
.sources {
    display: flex;
    align-items: baseline;
    flex-wrap: wrap;
    gap: 4px 14px;
}
.caution {
    border-left: 3px solid #a57424;
    padding-inline-start: 10px;
    color: #694511;
}
label {
    display: block;
    margin-top: 12px;
}
select {
    display: block;
    width: 100%;
    min-width: 0;
    margin-top: 6px;
    padding: 9px 11px;
    border: 1px solid #bdcdc3;
    border-radius: 6px;
    background-color: #fff;
    color: var(--atlas-ink);
    font:
        400 16px/1.4 system-ui,
        sans-serif;
}
</style>
