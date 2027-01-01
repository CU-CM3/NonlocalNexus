<script setup>
import GalaxyIcon from './GalaxyIcon.vue';
defineProps( {
    href: { type: String, required: true },
    label: { type: String, required: true },
} );
</script>

<template>
    <a class="galaxy-link" :href="href" :aria-label="label" :title="label">
        <slot />
        <GalaxyIcon />
    </a>
</template>

<style scoped>
.galaxy-link {
    display: inline-flex;
    align-items: center;
    justify-content: center;
    gap: 6px;
    min-width: 36px;
    min-height: 36px;
    border-radius: 6px;
}
.galaxy-link:hover {
    background: #e6f1ec;
}
</style>
