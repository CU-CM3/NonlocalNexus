# Atlas provenance and historical material

The import uses the public reading edition of
[Nonlocal Atlas](https://github.com/CU-CM3/NonlocalAtlasDemo/tree/174311e5f6b8b1e72c0708ecbcfe277132cdb282)
and the [first Nexus snapshot](https://github.com/CU-CM3/NonlocalNexus/tree/4e4acd949e5b7611d2e0a2e6ba9d0a0be265ec59).
Each result is identified by its full ID including the version after `@`.

| Material | First Nexus snapshot | Added from Atlas | Combined |
| --- | ---: | ---: | ---: |
| Papers | 20 | 77 | 97 |
| Theoretical results | 125 | 454 | 579 |
| Numerical results | 14 | 32 | 46 |
| Full proofs | 119 | 354 | 473 |
| Paper application modules | 461 | 4,405 | 4,866 |
| Reproducible numerical studies | 4 | 6 | 10 |

The [research records](../records/nexus.json) contain the selected public papers, versions,
reviews, corrections and links. Selection was applied once to the source collection. Applying
the original citation threshold a second time after removing withdrawn versions would discard
papers whose selection depended on those earlier links. The withdrawal and version holds
remain in the [publication filter](../scripts/model.mjs).

The 893 Core modules and 461 existing applications retain the Nexus source text.
Incoming imports refer to `NonLocalLib.Core`. Nine abbreviated references in five P4
modules now name their Core declarations explicitly. The mathematical kernels and
Mathlib probability kernels keep their own names. The [edition records](../lean/editions.json)
retain the original review revisions. Their proof digests bind the checked types and the
transitive source files in the new layout. The reader links to the exact source commit
selected by the published manifest. Local regression tests compared the versioned
statements and reviews with both original snapshots. Tests stay local to the checkout.

## Earlier material

- [Earlier proof pairs](EARLIER_PROOFS.md) link nine superseded revisions to their exact
  archived wording, theorem and review. Their historical URLs keep the original paths.
- [Lean 4.22.0-rc3](../lean-legacy/) preserves 23 steps from five public papers. It has a
  separate toolchain, dependency manifest and audit.
- [Four interoperation drafts](lean-experimental/) target Lean 4.37.0. They remain uncompiled
  examples and carry no verification status.
- [Discovery metadata](discovery.json) contains the 94 bibliographic suggestions outside
  the map in the Atlas snapshot. The 38 entries later than 2021 are for discovery only.
  Both research papers and supporting editions must meet the 2021 cutoff.

Only the [current Lean package](../lean/) supplies the published proof archive.
The historical material adds no proof badges or duplicate results.
