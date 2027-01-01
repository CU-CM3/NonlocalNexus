<script setup>
defineProps( { label: String, returning: Boolean } );
</script>

<template>
    <svg
        class="galaxy-icon"
        viewBox="0 0 24 24"
        width="20"
        height="20"
        fill="none"
        stroke="currentColor"
        stroke-width="1.65"
        stroke-linecap="round"
        stroke-linejoin="round"
        :role="label ? 'img' : undefined"
        :aria-label="label"
        :aria-hidden="label ? undefined : true"
    >
        <ellipse cx="12" cy="12" rx="12" ry="4.2" transform="rotate(-37 12 12)" />
        <path v-if="returning" d="M2 4v6h6M2 10a10 10 0 0 1 18-2" stroke-width="2" />
        <template v-else>
            <path
                d="M12 5c.8 5.3 1.7 6.2 7 7-5.3.8-6.2 1.7-7 7-.8-5.3-1.7-6.2-7-7 5.3-.8 6.2-1.7 7-7Z"
                fill="currentColor"
            />
            <circle cx="5.1" cy="4.9" r="1.3" stroke="none" fill="currentColor" />
        </template>
        <circle cx="18.9" cy="19.1" r="1.3" stroke="none" fill="currentColor" />
    </svg>
</template>

<style scoped>
.galaxy-icon {
    flex: none;
    vertical-align: middle;
}
</style>
