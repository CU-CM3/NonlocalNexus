# Nonlocal Nexus research

This branch supplies the [web reader](https://github.com/CU-CM3/NonlocalNexus/tree/main) with [paper records](records/nexus.json), [Lean proofs](lean/) and [numerical experiments](numerical/).
The first release covers 20 papers and 139 results through 2021.
It preserves the result IDs and versions from Nonlocal Atlas revision `174311e5f6b8b1e72c0708ecbcfe277132cdb282`.

## Maintain the research branch

Use Node.js 22.12 or later. No package installation is required.

1. Edit the sources and keep existing IDs stable. Check changed statements against [targets](lean/targets.json) and [editions](lean/editions.json).
2. Run `npm run export` and `npm run check`. These commands check the Lean audit, replay four numerical cases and verify the exported files. For proof changes, [rebuild the Lean package](lean/README.md#check-the-package).
3. Open a pull request against `research`. After merge, [GitHub Actions](.github/workflows/research.yml) publishes the [data files](data/) and updates the [manifest](manifest.json).
4. Run `git pull --ff-only` and `npm run verify` to check the published snapshot.

For a local release, commit the sources on `research` and run `npm run release`.
Keep the commit named in the manifest. The reader uses it to load one consistent version.

[GPL v3](LICENSE)
