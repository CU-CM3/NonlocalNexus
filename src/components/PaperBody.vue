<script setup>
import { ref } from 'vue';
import ContributionMatrix from './ContributionMatrix.vue';
import GalaxyLink from './GalaxyLink.vue';
import PaperMatches from './PaperMatches.vue';
import CommunityActions from './CommunityActions.vue';
import { paperGroupName } from '../paper-groups.js';
import { galaxyHref, paperHref } from '../router/index.js';
import { paperText } from '../paper-relations.js';
import { rich, safeExternalUrl } from '../reading.js';

const { page, index, prefix } = defineProps( {
    page: Object,
    index: Object,
    prefix: { type: String, default: '' },
} );
const emit = defineEmits( [ 'select' ] );
const { paper, claimId, theory, numerical } = page;
const { items } = index;
const group = paperGroupName( paper );
// In continuous reading, typeset a collapsed guide only when the reader opens it.
const guideReady = ref( !prefix );
const selectedSection =
    page.claimSection || ( theory.some( ( row ) => row.claim.id === claimId ) ? 'theory' : 'numerical' );
</script>

<template>
    <header :id="prefix + 'overview'">
        <div class="article-kicker">
            <span>{{ paper.id }} · {{ group }}</span>
            {{ paper.year }} · {{ paper.tier === 'core' ? 'Core paper' : 'Related paper' }}
            <a v-if="prefix" :href="paperHref( paper.id )">Open paper</a>
            <GalaxyLink
                v-else
                :href="galaxyHref( 'paper', paper.id )"
                label="View planet in Galaxy"
            />
        </div>
        <h1 :id="prefix ? prefix + 'title' : undefined" tabindex="-1">{{ paper.title }}</h1>
        <p class="byline">{{ paper.authors.join( ' · ' ) }}</p>
    </header>
    <div class="paper-reading">
        <PaperMatches v-if="page.mapMatches" :rows="page.mapMatches" :filters="page.mapFilters" />
        <div class="paper-conclusion">
            <strong>{{ paper.conclusion ? 'Main conclusion' : 'Overview' }}</strong>
            <p v-html="rich( paper.conclusion || paper.summary )"></p>
            <CommunityActions
                v-if="paper.conclusion || paper.summary"
                compact
                :paper="paper"
                :source="( paper.conclusion ? 'conclusion:' : 'paper:' ) + paper.id"
                :label="paper.conclusion ? 'Suggest a revision' : 'Update summary'"
            />
        </div>
        <details class="article-disclosure" @toggle.once="guideReady = true">
            <summary>Reading guide and source details</summary>
            <template v-if="guideReady">
                <p v-if="paper.conclusion" v-html="rich( paper.summary )"></p>
                <CommunityActions
                    v-if="paper.conclusion && paper.summary"
                    compact
                    :paper="paper"
                    :source="'paper:' + paper.id"
                    label="Update summary"
                />
                <ul v-if="paper.priorities?.length">
                    <li
                        v-for="priority in paper.priorities"
                        :key="priority"
                        v-html="rich( paperText( priority, items ) )"
                    ></li>
                </ul>
                <p
                    v-for="step in paper.readingGuide"
                    :key="step"
                    v-html="rich( paperText( step, items ) )"
                ></p>
                <p>{{ paper.versionLabel || paper.versionYear }}</p>
                <p v-if="paper.extractionNote" v-html="rich( paper.extractionNote )"></p>
                <p v-if="paper.citationCount != null">
                    <a :href="safeExternalUrl( paper.citationSource )" target="_blank" rel="noopener">
                        Crossref
                    </a>
                    listed {{ paper.citationCount }} citations on
                    {{ paper.citationCheckedAt.slice( 0, 10 ) }}.
                </p>
            </template>
        </details>
        <ContributionMatrix
            :paper="paper"
            :prefix="prefix"
            @select="emit( 'select', $event, 'theory' )"
            section="theory"
            :results="theory"
            :initial-id="selectedSection === 'theory' ? claimId : undefined"
        />
        <ContributionMatrix
            :paper="paper"
            :prefix="prefix"
            @select="emit( 'select', $event, 'numerical' )"
            section="numerical"
            :results="numerical"
            :initial-id="selectedSection === 'numerical' ? claimId : undefined"
        />
    </div>
</template>
