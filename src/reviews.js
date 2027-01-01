import { recordedStudy } from './numerical.js';
import { researchRevision, researchSource } from './research.js';
import { resultMarks } from './verification.js';

export const reviewKinds = {
    lean_fidelity: 'Lean fidelity review',
    numerical_reproduction: 'Numerical reproduction review',
};
export const reviewOptions = {
    lean_fidelity: {
        yes: 'Faithful to the theorem',
        partial: 'Partly faithful',
        no: 'Not faithful',
    },
    numerical_reproduction: {
        yes: 'Idea reproduced',
        partial: 'Partly reproduced',
        no: 'Not reproduced',
    },
};

// Use the same evidence as the result reader. A related model or a derived demo
// cannot support a claim about the original theorem or numerical experiment.
export function reviewTargets( rows ) {
    const revision = researchRevision();
    const targets = new Map();
    if ( !revision ) return targets;
    for ( const row of rows ) {
        const { claim, section, evidence } = row;
        const [ mark ] = resultMarks( row );
        if ( !mark || !/@[1-9]\d*$/.test( claim.id ) ) continue;
        if ( section === 'theory' && mark === 'full' ) {
            const record = evidence.find(
                ( e ) => e.claimId === claim.id && e.kind === 'formal' && e.status === 'passed',
            );
            if ( !record?.url?.startsWith( researchSource( revision, 'lean/' ) ) ) continue;
            targets.set( claim.id, {
                kind: 'lean_fidelity',
                claim,
                revision,
                primary: row.lean.primary,
                scope: record.scope,
                codeUrl: record.url,
            } );
        } else if ( section === 'numerical' ) {
            const record = evidence.find( ( e ) => e.claimId === claim.id && recordedStudy( e ) );
            if ( !record ) continue;
            targets.set( claim.id, {
                kind: 'numerical_reproduction',
                claim,
                revision,
                partial: mark === 'some',
                scope: record.scope,
                codeUrl: researchSource( revision, 'numerical/replications.js' ),
            } );
        }
    }
    return targets;
}

// A mixed result can appear in both sections of a paper.
export function reviewFor( targets, claim, section = claim.section ) {
    const item = targets.get( claim.id );
    const kind = section === 'numerical' ? 'numerical_reproduction' : 'lean_fidelity';
    return item?.kind === kind ? item : undefined;
}

// Reviews are moderated comments. The fixed title keeps the judgement and exact
// research commit readable in Supabase and older readers without changing the RPC.
export function reviewTitle( kind, verdict, revision ) {
    return [ reviewKinds[ kind ], reviewOptions[ kind ][ verdict ], revision ].join( ' · ' );
}

export function readReview( row ) {
    if ( row.kind !== 'comment' || row.doi !== null || !/@[1-9]\d*$/.test( row.target_id ) ) return;
    const parts = row.title.split( ' · ' );
    if ( parts.length !== 3 || !/^[0-9a-f]{40}$/.test( parts[ 2 ] ) ) return;
    const kind = Object.keys( reviewKinds ).find( ( k ) => reviewKinds[ k ] === parts[ 0 ] );
    if ( !kind ) return;
    const verdict = Object.keys( reviewOptions[ kind ] ).find(
        ( v ) => reviewOptions[ kind ][ v ] === parts[ 1 ],
    );
    if ( verdict ) return { kind, verdict, revision: parts[ 2 ] };
}
