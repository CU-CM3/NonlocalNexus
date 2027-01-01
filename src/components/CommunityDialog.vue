<script setup>
import { inject, nextTick, ref, watch } from 'vue';
import { communityKey } from '../participation.js';
import { reviewKinds } from '../reviews.js';
import CommunityPapers from './CommunityPapers.vue';
import CommunityIcon from './CommunityIcon.vue';

const { request } = inject( communityKey );
const dialog = ref( null );
watch( request, async ( value ) => {
    if ( !value ) return dialog.value?.close();
    await nextTick();
    if ( request.value !== value || !dialog.value ) return;
    dialog.value.showModal();
    dialog.value.scrollTop = 0;
} );
</script>

<template>
    <dialog
        ref="dialog"
        class="community-dialog"
        aria-labelledby="community-heading"
        @close="!dialog.open && ( request = null )"
        @keydown.stop
    >
        <template v-if="request">
            <header :data-community="request.fixed ? 'review' : 'contribute'">
                <h2 id="community-heading">
                    <CommunityIcon :review="!!request.fixed" />
                    {{ request.fixed ? reviewKinds[ request.fixed.kind ] : 'Contribute' }}
                </h2>
                <button type="button" autofocus @click="dialog.close()">Close</button>
            </header>
            <CommunityPapers :context="request" :fixed="request.fixed" />
        </template>
    </dialog>
</template>

<style scoped>
.community-dialog {
    width: min(60rem, calc(100% - 24px));
    max-width: none;
    max-height: calc(100dvh - 32px);
    color: var(--atlas-ink);
    background: white;
    padding: 0;
    border: 1px solid var(--line);
    border-radius: 14px;
    box-shadow: 0 16px 60px #102c2333;
    overflow: auto;
    overscroll-behavior: contain;
    scroll-padding-top: 82px;
}
.community-dialog::backdrop {
    background: #111a2c85;
}
header,
h2 {
    display: flex;
    align-items: center;
    gap: 10px;
}
header {
    position: sticky;
    top: 0;
    background: white;
    z-index: 1;
    padding: 12px var(--panel-inset);
    border-top: 5px solid var(--action-fill);
    border-bottom: 1px solid var(--line);
    justify-content: space-between;
}
h2 {
    margin: 0;
    font-size: clamp(16px, 3vw, 19px);
    line-height: 1.25;
}
.community-icon {
    color: var(--action-edge);
    flex: none;
}
button {
    min-height: 38px;
    font-size: 14px;
}
</style>
