# Nonlocal Nexus research

Explore [Nonlocal Nexus](https://cu-cm3.github.io/NonlocalNexus/) in your browser.
The default branch, `research`, contains the [paper records](records/nexus.json), [Lean proofs](lean/) and [numerical experiments](numerical/).
It covers **97 papers and 651 versioned results** through 2021. The 605 theory records
include 499 complete Lean proofs, 81 checked steps and 25 related models. Of the complete
proofs, 295 match the selected paper statements and 204 cover explicitly revised statements.
The 46 numerical records include ten reproducible studies and a separate worked example.

The 605 theory records represent 579 distinct results. Of these, 499 have at least one
version with a complete proof. Each of the 26 new revisions retains its earlier version
and its original proof status. For example, [N11 Theorem 5](https://cu-cm3.github.io/NonlocalNexus/#paper/N11/N11-t5%402?section=theory)
distinguishes spectral upper bounds from the extra conditions for matching lower bounds.
Check the assumptions for the selected version before citing a proof.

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
