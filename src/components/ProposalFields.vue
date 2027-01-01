<script setup>
import { computed, useId } from 'vue';
import { paperGroupName } from '../paper-groups.js';

const draft = defineModel( { type: Object, required: true } );
const { papers, sources, disabled, more } = defineProps( {
    papers: { type: Array, required: true },
    sources: { type: Map, required: true },
    disabled: Boolean,
    more: Boolean,
} );
const fieldList = useId();
const fields = computed( () => new Set( papers.map( paperGroupName ) ) );
const sourceGroups = computed( () => {
    const groups = new Map();
    for ( const [ key, source ] of sources ) {
        if ( !groups.has( source.group ) ) groups.set( source.group, [] );
        groups.get( source.group ).push( { key, label: source.label } );
    }
    return groups;
} );
const current = computed( () => sources.get( draft.value.source ) );
</script>

<template>
    <template v-if="draft.kind === 'summary_update'">
        <label>
            Summary to update
            <select v-model="draft.source" name="source" :disabled="disabled" required>
                <option disabled value="">Choose a summary</option>
                <optgroup v-for="[ group, options ] in sourceGroups" :key="group" :label="group">
                    <option v-for="item in options" :key="item.key" :value="item.key">
                        {{ item.label }}
                    </option>
                </optgroup>
            </select>
        </label>
        <p v-if="more">Select Load more in the feed to include older community summaries.</p>
        <div v-if="current" class="current-summary">
            <strong>{{ current.group }} · {{ current.label }}</strong>
            <p>{{ current.text }}</p>
        </div>
        <p>Readers can compare your proposal with the original. The original stays in place.</p>
    </template>
    <template v-else>
        <label>
            Scope
            <select v-model="draft.scope" name="scope" :disabled="disabled" required>
                <option v-if="draft.kind !== 'summary'" value="project">Whole project</option>
                <option value="field">Research field</option>
                <option value="papers">One or more papers</option>
                <option v-if="draft.kind !== 'summary'" value="result">Specific result</option>
            </select>
        </label>
        <label v-if="draft.scope === 'field'">
            Research field
            <input
                v-model="draft.field"
                name="field"
                :list="fieldList"
                placeholder="Select or enter a field"
                :disabled="disabled"
                required
            />
            <datalist :id="fieldList">
                <option v-for="field in fields" :key="field" :value="field"></option>
            </datalist>
        </label>
        <fieldset v-if="draft.scope === 'papers'" :disabled="disabled">
            <legend>Choose papers</legend>
            <p class="selection" aria-live="polite">
                {{
                    draft.papers.length
                        ? 'Selected · ' + draft.papers.join( ', ' )
                        : 'Select one or more papers.'
                }}
            </p>
            <div class="paper-list">
                <label v-for="paper in papers" :key="paper.id">
                    <input v-model="draft.papers" type="checkbox" name="papers" :value="paper.id" />
                    <span>{{ paper.id }} · {{ paper.shortTitle || paper.title }}</span>
                </label>
            </div>
        </fieldset>
    </template>
</template>

<style scoped>
fieldset,
.current-summary {
    min-width: 0;
    margin: 8px 0 14px;
    padding: 10px;
    border: 1px solid #bdcdc3;
    border-radius: 6px;
    background: white;
}
.current-summary p {
    margin: 6px 0 0;
    white-space: pre-wrap;
}
.selection {
    margin: 0 0 6px;
    color: var(--green);
    font-weight: 600;
}
.paper-list {
    max-height: 15rem;
    overflow: auto;
}
.paper-list label {
    display: flex;
    align-items: baseline;
    gap: 8px;
    padding: 6px;
    cursor: pointer;
    font-weight: 400;
}
.paper-list label:has(:checked) {
    background: #e5f3ec;
}
.paper-list input {
    accent-color: var(--green);
    flex-shrink: 0;
    margin: 0;
}
</style>
