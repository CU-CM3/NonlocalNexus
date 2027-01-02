<script setup>
import { computed } from 'vue';
import MapIcon from '../galaxy/MapIcon.vue';
import { inYearRange } from '../publication-years.js';

const { years } = defineProps( { years: { type: Object, required: true } } );
const range = defineModel( { type: Object, required: true } );
const peak = computed( () => Math.max( 1, ...years.counts.values() ) );
const span = computed( () => years.last - years.first );
const position = ( year ) => ( ( year - years.first ) / span.value ) * 100;
const allYears = computed(
    () => range.value.first === years.first && range.value.last === years.last,
);
</script>

<template>
    <div v-if="span" class="publication-years" role="group" aria-label="Publication years">
        <span>{{ range.first }}</span>
        <div
            class="year-track"
            title="The bars show the number of papers published each year."
            :style="{
                '--start': position( range.first ) + '%',
                '--end': position( range.last ) + '%',
                '--half': ( position( range.last ) - position( range.first ) ) / 2 + 'cqw',
            }"
        >
            <div class="distribution" aria-hidden="true">
                <i
                    v-for="[ year, count ] in years.counts"
                    :key="year"
                    :class="{ included: inYearRange( year, range ) }"
                    :style="{
                        left: position( year ) + '%',
                        height: ( count / peak ) * 100 + '%',
                        width: 70 / span + '%',
                    }"
                ></i>
            </div>
            <input
                class="start-year"
                type="range"
                aria-label="Start year"
                :min="years.first"
                :max="range.last"
                step="1"
                :value="range.first"
                @input="range = { ...range, first: $event.target.valueAsNumber }"
            />
            <input
                class="end-year"
                type="range"
                aria-label="End year"
                :min="range.first"
                :max="years.last"
                step="1"
                :value="range.last"
                @input="range = { ...range, last: $event.target.valueAsNumber }"
            />
        </div>
        <span>{{ range.last }}</span>
        <button
            type="button"
            aria-label="All years"
            :aria-description="`Show all years (${years.first}–${years.last})`"
            :disabled="allYears"
            @click="range = { first: years.first, last: years.last }"
        >
            <MapIcon name="reset" />
        </button>
    </div>
</template>

<style scoped>
.publication-years {
    --accent: var(--green);
    --rail: #d9e1df;
    --surface: #fff;
    display: flex;
    align-items: center;
    gap: 6px;
    min-width: 0;
    padding: 0 4px 0 12px;
    border-radius: 10px;
    border: 1px solid var(--line);
    background: var(--surface);
    box-shadow: 0 2px 8px #1533220d;
    font-size: 14px;
    font-weight: 600;
    line-height: 1.3;
    font-variant-numeric: tabular-nums;
    white-space: nowrap;
    color: var(--accent);
}
.publication-years button {
    display: grid;
    place-items: center;
    flex: none;
    width: 34px;
    min-height: 34px;
    border: 0;
    padding: 0;
    background: color-mix(in srgb, var(--accent) 8%, transparent);
    color: inherit;
}
.publication-years button:disabled {
    opacity: 0.75;
    background: transparent;
}
.publication-years button:enabled:hover {
    background-color: color-mix(in srgb, var(--accent) 14%, transparent);
}
.year-track {
    --thumb: 24px;
    container-type: inline-size;
    position: relative;
    flex: 1;
    height: 42px;
    margin-inline: var(--thumb);
}
.distribution {
    position: absolute;
    inset: 5px 0 15px;
}
.distribution i {
    position: absolute;
    bottom: 0;
    min-height: 2px;
    max-width: 10px;
    border-radius: 2px 2px 0 0;
    background: var(--rail);
    transform: translateX(-50%);
}
.distribution .included {
    background: color-mix(in srgb, var(--accent) 45%, var(--surface));
}
.year-track::before,
.year-track::after {
    content: '';
    position: absolute;
    bottom: 12px;
    height: 3px;
    left: -12px;
    right: -12px;
    background: var(--rail);
    pointer-events: none;
}
.year-track::after {
    left: calc(var(--start) - 12px);
    right: calc(100% - var(--end) - 12px);
    background: var(--accent);
}
/* Each native range ends at its neighbor. Offset the two thumbs by one
   diameter so both remain draggable when the user selects a single year. */
input {
    appearance: none;
    position: absolute;
    z-index: 1;
    margin: 0;
    height: 100%;
    padding: 15px 0 0;
    background: transparent;
    border: 0;
    cursor: pointer;
    touch-action: pan-y;
}
.start-year {
    left: calc(-1 * var(--thumb));
    width: calc(var(--end) + var(--thumb));
}
.end-year {
    left: var(--start);
    width: calc(100% - var(--start) + var(--thumb));
    /* A click between the thumbs moves the nearer one. */
    clip-path: inset(-3px -3px -3px var(--half));
}
input::-webkit-slider-thumb {
    appearance: none;
    width: var(--thumb);
    height: var(--thumb);
    border: 3px solid transparent;
    border-radius: 50%;
    background: var(--accent) padding-box;
    box-shadow:
        inset 0 0 0 2px var(--surface),
        var(--ring, 0 0 transparent);
}
input::-moz-range-thumb {
    box-sizing: border-box;
    width: var(--thumb);
    height: var(--thumb);
    border: 3px solid transparent;
    border-radius: 50%;
    background: var(--accent) padding-box;
    box-shadow:
        inset 0 0 0 2px var(--surface),
        var(--ring, 0 0 transparent);
}
.year-track input:focus-visible {
    outline: none;
    --ring: 0 0 0 2px var(--focus);
}
@media (forced-colors: active) {
    .publication-years {
        --surface: Canvas;
        --accent: ButtonText;
        --rail: GrayText;
    }
    .year-track {
        forced-color-adjust: none;
        --focus: Highlight;
    }
}
</style>
