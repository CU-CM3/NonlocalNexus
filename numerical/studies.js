// A check is deliberately pinned to one mathematical record and edition.
// A later version or a different experiment requires its own registration.
export const studyFile = 'data/replications.json';
export const studyUrl = './' + studyFile;
export const studies = {
    'N3-figure-1@1': {
        grade: 'run',
        alternative: 'Match the local mean',
        summary:
            'All three constant-element profiles in Figure 1 are reproduced at the plotted cell centers.',
        scope: 'Example 3 at δ = h. A separate comparison to the locked 2017 PDF checked all 1,072 plotted coordinates. Maximum deviations in either direction were below 0.26 pt for the stars and 0.003 pt for the finer marks. The free additive constant is inferred. This reconstruction does not use the authors’ code.',
        fingerprint: '5dc7983b6b5948a29184012876bfef4a203cdbb111ddbc06cd2275a2234a576b',
        paperSha256: '5d8632c6bf3f46f409dc0aca2122fc13286bd7673268cb716ecdda1967c64565',
    },
    'N7-result-5@1': {
        grade: 'run',
        alternative: 'Perturb the grid',
        summary:
            'All six uniform meshes reproduce the two error norms and spectral condition number in Table 1.',
        scope: 'Example 1 on (0,1), including the exterior jump. The check covers the 18 tabulated measurements for the manufactured solution. It makes no inference about other loads or a general convergence theorem.',
        fingerprint: 'ca1b0eaf15e0f17209293dcd9c070c7438a55d63161586cb536a3eea855a90f4',
        paperSha256: '2d674182350e3909a9f9cf7bc45fbe53a5540c7e7a764cd299b1e1fc9fda44c9',
    },
    'N7-result-6@1': {
        grade: 'some',
        alternative: 'Change the seed',
        summary: 'Pinning the two interface nodes gives approximately second-order L² convergence.',
        scope: 'Example 2, Tables 4–5. The runs use a specified random sequence. The sequence used by the authors is unknown. Compare rates and the effect of fixing both interfaces.',
        fingerprint: 'd200155a499be07fa10fccc7c3a363f958f1568e72252625578bff9382b5b1b6',
        paperSha256: '2d674182350e3909a9f9cf7bc45fbe53a5540c7e7a764cd299b1e1fc9fda44c9',
    },
    'N7-result-7@1': {
        grade: 'some',
        alternative: 'Change the seed',
        summary:
            'Uniform-grid errors agree with Table 6. The seeded grid also gives approximately second-order solution errors.',
        scope: 'Example 3, Tables 6–7. All ten uniform errors agree at printed precision. The perturbed-grid comparison in Table 7 is limited to a new random sequence.',
        fingerprint: 'ce72d6d23c4c19046f6b2e5de76e02ef63e766d6a248b5f730acd3e18accccbf',
        paperSha256: '2d674182350e3909a9f9cf7bc45fbe53a5540c7e7a764cd299b1e1fc9fda44c9',
    },
};

export function studyCommand( id ) {
    return 'node reproduce.mjs ' + id;
}

export function recordedStudy( record ) {
    const id = record?.claimId;
    if ( !Object.hasOwn( studies, id ) ) return null;
    const s = studies[ id ];
    return record.id === 'replay-' + id &&
        record.kind === 'numerical' &&
        record.status === 'passed' &&
        record.widget === 'numerical-replay' &&
        record.url === studyUrl &&
        record.scope === s.scope &&
        record.summary === s.summary &&
        record.command === studyCommand( id ) &&
        /^[a-f0-9]{64}$/.test( record.artifactSha256 )
        ? s
        : null;
}

export function isStudyRecord( record ) {
    return (
        record.widget === 'numerical-replay' ||
        record.url === studyUrl ||
        record.id?.startsWith( 'replay-' )
    );
}
