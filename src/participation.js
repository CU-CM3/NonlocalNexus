import { computed, onBeforeUnmount, provide, ref, shallowRef } from 'vue';
import { communityClient } from './community.js';
import { reviewTargets } from './reviews.js';

export const communityKey = Symbol( 'Community' );

// The reader and the standalone Lean library each own one dialog, inventory
// and cooldown. Opening another result must not restart the submission timer.
export function provideCommunity( library, rows, navigate ) {
    const client = communityClient(
        import.meta.env.VITE_SUPABASE_URL,
        import.meta.env.VITE_SUPABASE_PUBLISHABLE_KEY,
    );
    if ( !client ) return null;
    const targets = computed( () => reviewTargets( rows.value ) );
    const request = shallowRef( null );
    const counts = shallowRef( null );
    const loading = ref( false );
    const failed = ref( false );
    const remaining = ref( 0 );
    let timer;
    let checkedAt = 0;

    async function loadCounts( force = false ) {
        if ( loading.value || ( !force && Date.now() - checkedAt < 60000 ) ) return;
        loading.value = true;
        failed.value = false;
        try {
            counts.value = await client.reviewCounts( targets.value );
        } catch {
            // An unavailable feed cannot tell us whether a result needs its first review.
            counts.value = null;
            failed.value = true;
        } finally {
            checkedAt = Date.now();
            loading.value = false;
        }
    }

    function startCountdown( seconds ) {
        clearInterval( timer );
        const deadline = Date.now() + seconds * 1000;
        remaining.value = seconds;
        timer = setInterval( () => {
            remaining.value = Math.max( 0, Math.ceil( ( deadline - Date.now() ) / 1000 ) );
            if ( !remaining.value ) clearInterval( timer );
        }, 1000 );
    }
    onBeforeUnmount( () => clearInterval( timer ) );

    function open( trigger, options ) {
        trigger.focus( { preventScroll: true } );
        request.value = options;
    }
    const community = {
        client,
        library,
        targets,
        request,
        counts,
        loading,
        failed,
        loadCounts,
        remaining,
        startCountdown,
        open,
        navigate,
    };
    provide( communityKey, community );
    return community;
}
