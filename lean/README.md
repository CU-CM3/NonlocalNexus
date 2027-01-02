# NonLocalLib

Use Lean 4.37.1 with the pinned [Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).
`import NonLocalLib` loads the [Core library](NonLocalLib/Core.lean) with 4,503 theorems in 1,089 modules.
Import [paper applications](NonLocalLib/Application.lean) separately, for example `import NonLocalLib.Application.S02Spatial`.
For a small standalone example, run `lake build Client` in [Examples/Client](Examples/Client/Client.lean)
after building the library. The example imports only `NonLocalLib.Core.Profile` from NonLocalLib.

## Check the package

Run these commands here with Node.js 22.12 or later.

| Command | Check |
| --- | --- |
| `node scripts/audit.mjs --verify-only` | Compare source hashes with the [stored audit](audit.json). |
| `node scripts/audit.mjs` | Build Core and Application, then check the compiled declarations. |

The full build needs Git, elan and network access for dependencies.
Use [targets](targets.json) and [editions](editions.json) to check which statement and assumptions a proof covers.
The package uses the committed Lake manifest. Keep dependency revisions fixed when checking a release.
The inspector needs local compiled objects. When using Lake's artifact cache, restore all artifacts
before invoking the inspector. On Windows, its default inspection batch contains 250 modules.

## Update a proof in the research checkout

Keep reusable lemmas in `NonLocalLib/Core/`. Put paper-specific lemmas in
`NonLocalLib/Application/`. A versioned `-- claim:` line belongs directly above the
documentation for the relevant public theorem. Include its `#print axioms` check.
After adding a module, run `node scripts/modules.mjs --write` here to synchronize both entry points.

Review the statement, source edition, declaration type, transitive axioms and imported sources.
A new full-proof review requires the exact theorem and a separate mathematical correspondence
check. A source digest alone cannot supply this review. A changed dependency can invalidate a
review even when its main theorem file is unchanged.

From the research repository root, use the following commands after review.

```sh
node lean/scripts/audit.mjs --nexus records/nexus.json --write
npm run lock:lean
npm run export
npm run check
```

The first command checks compiled terms, imported modules, declaration ranges, source hashes and
edition bindings before replacing the audit. `lock:lean` checks that audit again and records the
allowlisted package files in `release.json`. It never changes `editions.json` or proof scope.
To compare a fresh compilation against a stored audit, run the first command without `--write`.
Run `npm test` as well if the optional local regression tests are installed.

## Credits

Earlier work drew on Tau Ceti's [Galerkin estimates](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/NumericalAnalysis/Galerkin/QuasiOptimality.lean) and [Fourier multipliers](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Analysis/Fourier/Torus/Multiplier.lean), and on PDEAtlas's [variational operators](https://github.com/lean-dojo/PDEAtlas/blob/31093401370ba22116568624ad96f6999631386e/PDE/Analysis/Variational/LaxMilgram.lean).
Both projects use Apache 2.0 ([Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/LICENSE), [PDEAtlas](https://github.com/lean-dojo/PDEAtlas/blob/31093401370ba22116568624ad96f6999631386e/LICENSE)).
This package depends directly on Mathlib.
