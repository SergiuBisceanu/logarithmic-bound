# Verification and manuscript coverage

The default Lean build proves the main logarithmic area bounds and sharp projection theorem. It also includes the manuscript's list of exactly $k$ depth-$k$ paths in [Manuscript.lean](../PermutationStrips/Manuscript.lean). The [coverage map](coverage.md) matches the manuscript's claims to formal declarations and records where the proof routes or constants differ.

## Checked release

**Both checks passed.** The project build was run after cleaning this package's build products. All 84 local Lean modules were rebuilt, including the entry module and its transitive axiom guard. Dependency build products were obtained at the pinned manifest revisions.

| Check | Exit status | Elapsed time | Evidence |
| --- | ---: | ---: | --- |
| Fresh `lake build` | 0 | 171.497 seconds | [Build log](lean-build.log) |
| `lake env lean PermutationStrips/Manuscript.lean` | 0 | 8.348 seconds | [Corollary log](lean-manuscript.log) |

The corollary reports:

```text
'PermutationStrips.HalfSwap.exists_depth_many_ensemble' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The [machine-readable record](record.json) contains the actual command results, UTC timestamps, tool versions, dependency pin and file hashes. Its `base_commit` identifies the repository revision from which this update was prepared. The checked release sources are identified by [SHA256SUMS](SHA256SUMS), which belongs to this commit. The new corollary is part of the default import graph. It does not require an external supplementary file.

## What is covered

The main area bounds include the lower leading constants $2$ and $\frac{\pi^2}{4}$. The projection theorem includes a single compact witness for all scales, exact Euclidean length one, uniform coordinate marginals, null oblique projections and Ahlfors regularity. The exact-$k$ path corollary has square budget $e^{8k}$ and weighted mean bound $\frac{2817}{k}$ under its stated weight hypotheses.

The formal path-necessity statements use scales $u\ge16$, while the manuscript allows $u\ge8$. The entropy identity, sharper slide and Favard constants, and the KC3 comparisons have further coverage distinctions listed in the [claim-by-claim map](coverage.md). Lean checks formal source. The correspondence with the prose is established by that source audit.

## Reproduce the check

Use the source revision containing this record, with the Lean toolchain specified by [lean-toolchain](../lean-toolchain). From the repository root:

```bash
lake exe cache get
lake clean permutationStrips
lake build
lake env lean PermutationStrips/Manuscript.lean
sha256sum --check verification/SHA256SUMS
```

The package-specific clean leaves dependency build products available. The fresh build reruns the namespace-wide axiom guard. To rerun that guard directly after an already cached build, use `lake env lean PermutationStrips.lean`.

| Dependency | Pin |
| --- | --- |
| Lean | `leanprover/lean4:v4.24.0` |
| Mathlib | `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` |
| Other dependencies | Eight revisions in [lake-manifest.json](../lake-manifest.json) |

The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The [static audit](static-audit.json) records the local import closure, the two axiom guards and a source scan for placeholders or custom axiom/evaluator declarations. The build rechecked the project sources using the pinned dependency build products.

## Manuscript identity

The published manuscript is 11 pages. These are the exact checked document bytes:

| File | SHA-256 |
| --- | --- |
| [TeX source](../permutation-strips.tex) | `becea53b1ff62df361e4bdcbba9a1874444ebe32dfd233efc2d5b4ed9dc98793` |
| [PDF](../permutation-strips.pdf) | `9d72f9f4e67e18957b18d16e5b16d9ed2bf8fefc42566464f2610f76923e8645` |

`SHA256SUMS` also identifies all local Lean sources, build pins, these notes, the static audit and the two command logs. The manifest excludes itself and `record.json` to avoid a circular hash dependency. The record includes the manifest's hash.
