# NonLocalLib

Use Lean 4.37.1 with the pinned [Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).
`import NonLocalLib` loads the [Core library](NonLocalLib/Core.lean) with 3,733 theorems in 893 modules.
Import [paper applications](NonLocalLib/Application.lean) separately, for example `import NonLocalLib.Application.S02Spatial`.

## Check the package

Run these commands here with Node.js 22.12 or later.

| Command | Check |
| --- | --- |
| `node scripts/audit.mjs --verify-only` | Compare source hashes with the [stored audit](audit.json). |
| `node scripts/audit.mjs` | Build Core and Application, then check the compiled declarations. |

The full build needs Git, elan and network access for dependencies.
Use [targets](targets.json) and [editions](editions.json) to check which statement and assumptions a proof covers.

## Credits

Earlier work drew on Tau Ceti's [Galerkin estimates](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/NumericalAnalysis/Galerkin/QuasiOptimality.lean) and [Fourier multipliers](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Analysis/Fourier/Torus/Multiplier.lean), and on PDEAtlas's [variational operators](https://github.com/lean-dojo/PDEAtlas/blob/31093401370ba22116568624ad96f6999631386e/PDE/Analysis/Variational/LaxMilgram.lean).
Both projects use Apache 2.0 ([Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/LICENSE), [PDEAtlas](https://github.com/lean-dojo/PDEAtlas/blob/31093401370ba22116568624ad96f6999631386e/LICENSE)).
This package depends directly on Mathlib.
