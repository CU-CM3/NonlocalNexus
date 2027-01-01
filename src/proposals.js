import { researchRevision } from './research.js';

export const proposalKinds = {
    improvement: 'Content improvement',
    direction: 'Research direction',
    summary: 'High-level summary',
    summary_update: 'Summary update',
};

export const proposalFields = {
    improvement: {
        label: 'Proposed improvement',
        hint: 'What is missing? Describe what to add and how it would help readers.',
    },
    direction: {
        label: 'Research question and next steps',
        hint: 'Describe the open question, why it matters and how you would investigate it.',
    },
    summary: {
        label: 'High-level summary',
        hint: 'Explain the main idea, how the results relate and what remains open. Cite the relevant papers.',
    },
    summary_update: {
        label: 'Proposed replacement',
        hint: 'Write the complete revised summary. Cite the evidence for the change.',
    },
};

const postId = /^[0-9a-f]{8}-(?:[0-9a-f]{4}-){3}[0-9a-f]{12}$/;
const catalogSource = /^(?:scope|group|paper|conclusion):[\w.-]+@[0-9a-f]{40}$/;
const invalidField = /[\u0000-\u001f\u007f\ud800-\udfff]/u;

// Only published text can serve as the original. A proposed revision never
// replaces the original in the list, even after a moderator publishes the post.
export function summarySources( library, entries = [] ) {
    const sources = new Map();
    for ( const item of entries ) {
        if ( item.kind === 'summary' && item.status === 'approved' && postId.test( item.id ) )
            sources.set( 'post:' + item.id, {
                group: 'Community summaries',
                label: [ item.title, item.field || item.ids?.join( ', ' ), item.id.slice( 0, 8 ) ]
                    .filter( Boolean )
                    .join( ' · ' ),
                text: item.notes,
            } );
    }
    const revision = researchRevision();
    if ( !revision || !library ) return sources;
    function add( group, key, label, text ) {
        if ( text?.trim() ) sources.set( key + '@' + revision, { group, label, text } );
    }
    for ( const note of library.groupNotes || [] )
        add( 'Across research areas', 'group:' + note.id, note.title, note.summary );
    for ( const [ field, label ] of Object.entries( {
        topic: 'Research topic',
        note: 'Collection scope',
        selectionNote: 'Core papers',
        relatedNote: 'Related papers',
    } ) )
        add( 'Collection', 'scope:' + field, label, library.scope?.[ field ] );
    for ( const paper of library.papers ) {
        const label = paper.id + ' · ' + ( paper.shortTitle || paper.title );
        add( 'Paper overviews', 'paper:' + paper.id, label, paper.summary );
        add( 'Main conclusions', 'conclusion:' + paper.id, label, paper.conclusion );
    }
    return sources;
}

// The guest RPC stores a proposal as a comment. Its target identifies the
// purpose and scope. The title and body stay readable in the moderation queue.
export function proposalEntry( draft, catalog, claims, sources ) {
    const { kind, scope } = draft;
    let target;
    if ( kind === 'summary_update' ) {
        if ( !sources.has( draft.source ) ) return { error: 'Choose a published summary.' };
        target = draft.source;
    } else if ( scope === 'field' ) {
        const field = draft.field?.trim();
        if ( !field || invalidField.test( field ) ) return { error: 'Enter a research field.' };
        target = 'field:' + encodeURIComponent( field );
    } else if ( scope === 'papers' ) {
        const selected = new Set( draft.papers );
        const ids = catalog.filter( ( paper ) => selected.has( paper.id ) ).map( ( paper ) => paper.id );
        if ( !ids.length || ids.length !== selected.size )
            return { error: 'Choose one or more papers from the catalog.' };
        target = 'papers:' + ids.join( ',' );
    } else if ( kind !== 'summary' && scope === 'result' ) {
        if ( !claims.some( ( claim ) => claim.id === draft.target_id ) )
            return { error: 'Choose a result from the catalog.' };
        target = 'result:' + draft.target_id;
    } else if ( kind !== 'summary' && scope === 'project' ) target = 'project';
    else return { error: 'Choose a scope for your contribution.' };

    const target_id = kind + ':' + target;
    if ( target_id.length > 255 )
        return { error: scope === 'field' ? 'Use a shorter field name.' : 'Select fewer papers.' };
    return {
        kind: 'comment',
        title: draft.title.trim(),
        target_id,
        doi: null,
        notes: draft.notes.trim(),
    };
}

export function readProposal( row ) {
    if ( row.kind !== 'comment' || row.doi !== null ) return;
    const [ kind, scope, ...parts ] = row.target_id.split( ':' );
    if ( !Object.hasOwn( proposalKinds, kind ) ) return;
    if ( kind === 'summary_update' ) {
        const source = row.target_id.slice( kind.length + 1 );
        if ( catalogSource.test( source ) || ( scope === 'post' && postId.test( source.slice( 5 ) ) ) )
            return { kind, source };
        return;
    }
    if ( kind !== 'summary' && scope === 'project' && !parts.length ) return { kind, scope };
    if ( parts.length !== 1 || !parts[ 0 ] ) return;
    const [ value ] = parts;
    if ( scope === 'field' ) {
        try {
            const field = decodeURIComponent( value );
            if ( field.trim() && !invalidField.test( field ) ) return { kind, scope, field };
        } catch {
            // Keep a malformed target visible as an ordinary comment.
        }
    }
    if ( scope === 'papers' && /^[\w.-]+(?:,[\w.-]+)*$/.test( value ) )
        return { kind, scope, ids: value.split( ',' ) };
    if ( kind !== 'summary' && scope === 'result' && /^[\w.-]+@[1-9]\d*$/.test( value ) )
        return { kind, scope, ids: [ value ] };
}
