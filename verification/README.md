# Verification and manuscript coverage

The default Lean build proves the main logarithmic area bounds and sharp projection theorem. It also includes the manuscript's list of exactly $k$ depth-$k$ paths in [Manuscript.lean](../PermutationStrips/Manuscript.lean). The [coverage map](coverage.md) matches the manuscript's claims to formal declarations and records where the proof routes or constants differ.

## Lean checks

**Both checks passed** for [the formal release](https://github.com/SergiuBisceanu/logarithmic-bound/tree/60402120568e237be2f1f17447653497d89c32ed). The 19-page edition keeps all 84 Lean modules, the toolchain and the dependency pins unchanged. The command results below belong to that earlier build. This manuscript update rebuilt the paper and the figure booklet without rerunning Lean.

| Check | Exit status | Elapsed time | Evidence |
| --- | ---: | ---: | --- |
| Fresh `lake build` | 0 | 171.497 seconds | [Build log](lean-build.log) |
| `lake env lean PermutationStrips/Manuscript.lean` | 0 | 8.348 seconds | [Corollary log](lean-manuscript.log) |

The corollary reports:

```text
'PermutationStrips.HalfSwap.exists_depth_many_ensemble' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The [machine-readable record](record.json) retains the commands, UTC timestamps, tool versions and input hashes of the Lean build. Its `base_commit` is the starting point of that formal update. Its `source_manifest` and `manuscript` fields identify this edition. The [original record](https://github.com/SergiuBisceanu/logarithmic-bound/blob/60402120568e237be2f1f17447653497d89c32ed/verification/record.json) identifies the earlier 11-page manuscript.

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

Both PDFs were built from the same TeX source. The [build instructions](../README.md#building-the-paper) explain how to extract the seven drawings and captions. The hashes identify the files distributed here. A local PDF rebuild can differ in metadata.

| File | Pages | SHA-256 |
| --- | ---: | --- |
| [TeX source](../permutation-strips.tex) | — | `b152fe73abbf440be26a5864635df809ee588bec7a3a8aa4879f89d13b55e382` |
| [Manuscript](../permutation-strips.pdf) | 19 | `8dac61264ef91388abb584b83bd05b499536634bda8c6b0be8357f43e4911d2f` |
| [Figures and captions](../permutation-strips-figures.pdf) | 7 | `45ca8fa97c26d2cc5bd1be81fa9f88a22fccc6399471d83b889275198ff02c81` |

The [manifest](SHA256SUMS) also covers the source extraction script, all local Lean sources, build pins, these notes, the static audit and the two command logs. It excludes itself and the record to avoid a circular hash dependency. The record includes the manifest hash.
