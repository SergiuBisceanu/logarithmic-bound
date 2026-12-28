# Permutation strips and sharp Favard decay

Divide the base of a unit square into $n$ equal intervals. Join each to an interval of the same length along the top. The least area covered is of order $1/\log n$, even if the top intervals must also form a partition.

2026-11-25 · [Paper](permutation-strips.pdf) · [Figures](permutation-strips-figures.pdf) · [LaTeX](permutation-strips.tex) · [Lean proofs and scope](verification/README.md)

## Building the paper

```sh
latexmk -pdf permutation-strips.tex
python3 atlas.py
latexmk -pdf permutation-strips-figures.tex
```

The Lean certificates are produced by LLMs.
