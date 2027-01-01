<script setup>
defineProps( { review: Boolean } );
</script>

<template>
    <svg
        class="community-icon"
        width="20"
        height="20"
        aria-hidden="true"
        viewBox="0 0 24 24"
        fill="none"
        stroke="currentColor"
        stroke-width="1.9"
        stroke-linecap="round"
        stroke-linejoin="round"
    >
        <template v-if="review">
            <path d="M10.5 21H5a2 2 0 0 1-2-2V4a2 2 0 0 1 2-2h9l5 5v3M13 2v6h6M7 8h2M7 12h3" />
            <circle cx="15.5" cy="15.5" r="4" />
            <path d="m18.5 18.5 4 4" />
        </template>
        <path
            v-else
            d="M13 4H5a2 2 0 0 0-2 2v13a2 2 0 0 0 2 2h13a2 2 0 0 0 2-2v-8M16.5 5.5l3 3M8 17l4-1L22 6a1.4 1.4 0 0 0 0-2l-2-2a1.4 1.4 0 0 0-2 0L8.8 12.2Z"
        />
    </svg>
</template>
