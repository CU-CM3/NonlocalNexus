# Nonlocal Nexus research

Explore [Nonlocal Nexus](https://cu-cm3.github.io/NonlocalNexus/) in your browser.
The default branch, `research`, contains the [paper records](records/nexus.json), [Lean proofs](lean/) and [numerical experiments](numerical/).
The collection covers **97 papers and 704 versioned results** through 2021.
The 658 theory records include 548 complete Lean proofs, 85 checked steps and 25 related models.
Of the complete proofs, 295 match the selected paper statements and 253 cover explicitly revised statements.
The 46 numerical records include ten reproducible studies and a separate worked example.

Of 579 distinct theoretical results, 548 have a complete proof for at least one version.
The 31 new proofs across 19 papers apply to revised statements. Each earlier version keeps its original grade.
Open the earlier and revised statements on the same paper page to compare their assumptions.

[Gaussian thresholding](https://cu-cm3.github.io/NonlocalNexus/#paper/G1/G1-t3-6%402?section=theory)
retains the finite risk bound for both thresholds and the asymptotic minimax factor under an explicit Gaussian observation model.
A [four-pixel counterexample](lean/NonLocalLib/Application/G1WhiteNoise.lean) shows that
independence and unit variance alone permit both thresholds to exceed that bound.
The [new B2 proof](https://cu-cm3.github.io/NonlocalNexus/#paper/B2/B2-result-1%403?section=theory)
derives the mean-zero estimate from an additional condition on transport along bonds.
A [unit interval example](lean/NonLocalLib/Application/B2UnitInterval.lean) verifies this
condition for a horizon that shrinks to zero at the boundary and proves a squared-norm bound with constant 19/4.
For this kernel a separate estimate at shrinking boundary intervals excludes the constant state
from the Dirichlet space. Both lifted Dirichlet and shifted Neumann problems then have unique solutions.
The [previous B2 step](https://cu-cm3.github.io/NonlocalNexus/#paper/B2/B2-result-1%402?section=theory)
and [original statement](https://cu-cm3.github.io/NonlocalNexus/#paper/B2/B2-result-1%401?section=theory) remain available.

[P5 Lemma 2.11](https://cu-cm3.github.io/NonlocalNexus/#paper/P5/P5-result-5%402?section=theory)
uses the monotonicity assumption in the Cambridge edition. [The P5 local limit](https://cu-cm3.github.io/NonlocalNexus/#paper/P5/P5-result-7%402?section=theory)
states a weak equation with the coefficient for a unit-mass profile and an explicit boundary approximation condition.
The [C7 revision](https://cu-cm3.github.io/NonlocalNexus/#paper/C7/C7-result-1%402?section=theory)
uses [arXiv v1](https://arxiv.org/abs/1805.08817v1). The [I4 journal steps](https://cu-cm3.github.io/NonlocalNexus/#paper/I4/I4-t2%402?section=theory)
are separate from the accepted manuscript. Check the selected version before citing a result.

Earlier examples include [N11 Theorem 5](https://cu-cm3.github.io/NonlocalNexus/#paper/N11/N11-t5%402?section=theory),
which distinguishes spectral upper bounds from the extra conditions for matching lower bounds.

The [first Nexus release](https://github.com/CU-CM3/NonlocalNexus/tree/4e4acd949e5b7611d2e0a2e6ba9d0a0be265ec59)
contributed 20 papers and 139 results. The [Atlas import](archive/README.md) preserves those
IDs, versions and proof reviews and adds 77 papers and 486 results from the same source revision.
Use [NonLocalLib.Core](lean/NonLocalLib/Core.lean) for reusable mathematics and
[NonLocalLib.Application](lean/NonLocalLib/Application.lean) for paper-specific arguments.
For each of the 23 [historical Lean 4.22.0-rc3 steps](lean-legacy/README.md#from-historical-steps-to-reviewed-theorems),
the comparison table links to its separately reviewed Lean 4.37.1 theorem and identifies the statement version.

## Project architecture

GitHub Pages serves the reader built from `main`. The browser loads the catalog from `research` and community posts from Supabase.
See the [README on `main`](https://github.com/CU-CM3/NonlocalNexus/blob/main/README.md#architecture) for the full architecture.

<p align="center">
  <a href="https://github.com/CU-CM3/NonlocalNexus/blob/main/README.md#architecture">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/CU-CM3/NonlocalNexus/main/docs/architecture-dark.png">
      <img width="680" alt="GitHub Actions deploys the reader from main. The browser loads research files and exchanges community posts with Supabase." src="https://raw.githubusercontent.com/CU-CM3/NonlocalNexus/main/docs/architecture.png">
    </picture>
  </a>
</p>

## From submission to publication

Moderators publish approved posts in the community feed. Curators open a separate pull request to add selected contributions to the catalog.
See the [submission and review instructions on `main`](https://github.com/CU-CM3/NonlocalNexus/blob/main/README.md#from-submission-to-publication).

<p align="center">
  <a href="https://github.com/CU-CM3/NonlocalNexus/blob/main/README.md#from-submission-to-publication">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/CU-CM3/NonlocalNexus/main/docs/submission-dark.png">
      <img width="880" alt="A moderator approves or rejects a post. A curator can propose an approved post for the catalog through a separate pull request." src="https://raw.githubusercontent.com/CU-CM3/NonlocalNexus/main/docs/submission.png">
    </picture>
  </a>
</p>

## Maintain the research branch

Use Node.js 22.12 or later. No package installation is required.

1. Start a topic branch from an up-to-date `research`. Keep existing IDs stable. Give a changed mathematical statement a new version. Check its exact edition, assumptions and source against [targets](lean/targets.json) and [editions](lean/editions.json).
2. For proof changes, [rebuild and inspect the Lean package](lean/README.md#check-the-package) before packaging it. Recheck the correspondence between the paper and the compiled theorem before updating any review.
3. Run `npm run export` and `npm run check`. They verify the stored audit, rerun the studies and check the exported files. If local tests are present, run `npm test` as well. The browser accepts only programs separately reviewed and pinned in [the reader](https://github.com/CU-CM3/NonlocalNexus/blob/main/src/replay-worker.js).
4. Before publishing, fetch the current branch and confirm that the checked commit is a fast-forward. Maintainers with direct write access can push the verified source changes to `research` when repository rules allow it. Respect branch protection and stop if the branch has diverged. [GitHub Actions](.github/workflows/research.yml) publishes the [data files](data/) and updates the [manifest](manifest.json). The site and deployment workflow live on `main`.
5. After publication, run `git pull --ff-only` on `research` and `npm run verify` to check the published snapshot.

For a local release, commit the sources on `research` and run `npm run release`.
Keep the commit named in the manifest. The reader uses it to load one consistent version.
Local website tests read the committed manifest on the local `research` branch first,
then `origin/research`. Use a separate clone for a trial release.

[GPL v3](LICENSE)
