# Permutation strips and sharp Favard decay

Divide the base of a unit square into $n$ equal intervals. Join each to an interval of the same length along the top. The least area covered is of order $1/\log n$, even if the top intervals must also form a partition.

2026-11-25 · [Paper](permutation-strips.pdf) · [Figures](permutation-strips-figures.pdf) · [LaTeX](permutation-strips.tex) · [Lean proofs and scope](verification/README.md)

## Building the paper

```sh
tectonic permutation-strips.tex
python3 atlas.py
tectonic permutation-strips-figures.tex
```

For a TeX Live build, substitute `latexmk -pdf` for `tectonic` in both commands.

The Lean certificates are produced by LLMs.
