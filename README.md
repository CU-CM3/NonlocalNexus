# Nonlocal Nexus research

Explore [Nonlocal Nexus](https://cu-cm3.github.io/NonlocalNexus/) in your browser.
The default branch, `research`, contains the [paper records](records/nexus.json), [Lean proofs](lean/) and [numerical experiments](numerical/).
The first release covers 20 papers and 139 results through 2021.
It preserves the result IDs and versions from Nonlocal Atlas revision `174311e5f6b8b1e72c0708ecbcfe277132cdb282`.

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

1. Edit the sources and keep existing IDs stable. Check changed statements against [targets](lean/targets.json) and [editions](lean/editions.json).
2. Run `npm run export` and `npm run check`. These commands check the Lean audit, replay four numerical cases and verify the exported files. For proof changes, [rebuild the Lean package](lean/README.md#check-the-package).
3. Open a pull request against `research`. After merge, [GitHub Actions](.github/workflows/research.yml) publishes the [data files](data/) and updates the [manifest](manifest.json).
4. Run `git pull --ff-only` and `npm run verify` to check the published snapshot.

For a local release, commit the sources on `research` and run `npm run release`.
Keep the commit named in the manifest. The reader uses it to load one consistent version.

[GPL v3](LICENSE)
