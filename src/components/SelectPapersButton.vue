<template>
    <button
        class="start-selection"
        type="button"
        aria-label="Select papers"
        aria-description="Select papers to view a subgraph"
    >
        <svg
            viewBox="0 0 20 20"
            width="18"
            height="18"
            fill="none"
            stroke="currentColor"
            stroke-width="1.6"
            aria-hidden="true"
        >
            <path d="M5 14 10 5l5 9H5Z" />
            <circle cx="10" cy="5" r="3" />
            <circle cx="5" cy="14" r="3" />
            <circle cx="15" cy="14" r="3" />
        </svg>
    </button>
</template>

<style scoped>
button.start-selection {
    display: inline-flex;
    align-items: center;
    justify-content: center;
    color: var(--green);
    background: var(--soft);
}
.start-selection circle {
    fill: white;
}
.start-selection:hover {
    background: var(--selected);
}
</style>
