# Verification and manuscript coverage

The default Lean build proves the main logarithmic area bounds and sharp projection theorem. It also includes the manuscript's list of exactly $k$ depth-$k$ paths in [Manuscript.lean](../PermutationStrips/Manuscript.lean). The [coverage map](coverage.md) matches the manuscript's claims to formal declarations and records where the proof routes or constants differ.

## Lean checks

**Both checks passed on 28 December 2026.** A fresh build of all 84 project modules used the [source revision before this edit](https://github.com/SergiuBisceanu/logarithmic-bound/tree/5828466ad7e46733c400df5a6d1e371dc7118430) and precompiled dependencies at the pinned revisions. All 84 Lean files and the three build inputs have identical hashes in this edition.

| Check | Exit status | Elapsed time | Evidence |
| --- | ---: | ---: | --- |
| Fresh `lake build` | 0 | 90.948 seconds | [Build log](lean-build.log) |
| `lake env lean PermutationStrips/Manuscript.lean` | 0 | 6.143 seconds | [Corollary log](lean-manuscript.log) |

The corollary uses the following axioms.

```text
'PermutationStrips.HalfSwap.exists_depth_many_ensemble' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The [machine-readable record](record.json) gives the commands, times, tool versions and input hashes. Its `base_commit` identifies the sources rebuilt for this check. Its `source_manifest` and `manuscript` fields identify this edition. The [previous record](https://github.com/SergiuBisceanu/logarithmic-bound/blob/5828466ad7e46733c400df5a6d1e371dc7118430/verification/record.json) preserves the earlier build.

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

Both PDFs were built from one TeX source with Tectonic. The [booklet](../permutation-strips-figures.pdf) collects the four drawings from §§1, 6, 9 and 14 with longer captions. The [build instructions](../README.md#building-the-paper) explain how to extract them. The hashes identify the files distributed here. A local PDF rebuild can differ in metadata.

| File | Pages | SHA-256 |
| --- | ---: | --- |
| [TeX source](../permutation-strips.tex) | — | `2bc713d7ffd55aeb9a6c7d10734263a49f5de1387765ec7fffd519718c13deb3` |
| [Manuscript](../permutation-strips.pdf) | 13 | `044794cfda0f01e8180121ad7b932684be14a8be3285693220f3cbc33ca21bbd` |
| [Figures and captions](../permutation-strips-figures.pdf) | 4 | `b76d5add2bf754bdc458f9b23928b2223d8a520ff4879b8784764db3e9c66cf5` |

The [manifest](SHA256SUMS) also covers the source extraction script, all local Lean sources, build pins, these notes, the static audit and the two command logs. It excludes itself and the record to avoid a circular hash dependency. The record includes the manifest hash.
