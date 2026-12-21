# Permutation strips and sharp Favard decay

[Manuscript (PDF)](permutation-strips.pdf) · [Figures and captions](permutation-strips-figures.pdf) · [TeX source](permutation-strips.tex) · [Lean certificate](PermutationStrips.lean) · [Exactly k paths](PermutationStrips/Manuscript.lean) · [Verification and coverage](verification/README.md)

Place $n$ equal vertical strips side by side in a unit square. Fix their bases and let their tops slide along the upper edge. How little of the square can they cover?

Reverse the order and all the strips coincide halfway up. Even so, they cover more than half the square. The trouble is that all the crossings happen at once. Where $m$ strips meet there are $\binom m2$ pairs, but we save only $m-1$ layers.

The least area is of order $\frac{1}{\log n}$. This answers Kaczynski’s second question, in which the tops may overlap, and Kuklinski’s version, in which they must partition their edge.

## Where the logarithm comes from

Take two strips. If one gains on the other at speed $v$, the distance gained at height $t$ is $s=vt$. So $\frac{dt}{t}=\frac{ds}{s}$. Measuring overlap this way lets us forget the speed. Summing over all pairs, the available overlap is exactly $\log n$ if every pair crosses completely.

How do we put the crossings to better use? Exchange alternate intervals with their partners half a unit away. Leave the others fixed. Put the same finer drawing inside each strip. A moving strip and a fixed neighbour now carry two translates of the same horizontal section $F$, measured in units of strip width. Slide one past the other. Each pair of points $x\lt y$ in $F$ meets at just one shift, $s=y-x$. Hence

```math
\int_0^1 |F\cap(F+s)|\,ds=\frac{|F|^2}{2}.
```

Varying the strip width makes this slide happen at a given height. A section of length $X$ loses at least a constant times $X^2$ on average at each useful step. After $k$ such steps its mean length is at most a constant times $\frac{1}{k}$. Near the edges we can afford longer sections. Figure 3 on page 6 shows how to choose the widths.

How can we get back to equal widths without losing the saving? Follow the segment $z$ in [Figures 4 and 5](permutation-strips-figures.pdf#page=4), on pages 7–8 of the paper. Its two ends give one dot in a square. Hall’s theorem lets us choose one such dot in each row and column of the grid. Draw the new strips around the chosen segments. At every height each new interval contains a point of the old drawing. Extending each of the $N$ old intervals by $1/n$ at either end therefore covers the new section. The area can grow by at most $2N/n$.

## From strips to projections

Record a strip by the square $I\times J$ of its possible endpoint pairs. Its section at height $t$ is the image of this square under $(x,y)\mapsto(1-t)x+ty$. To make the area small we averaged over heights. To make every oblique projection short we need one drawing that works at all heights.

Pages 9–14 show how to fit several independent sequences of slides into one square. Nesting these patterns gives a compact set of length one. Its length is distributed uniformly on each coordinate axis, yet every oblique projection has length zero.

## Does the minimum fall at every step?

Write $\alpha(n)$ for Kaczynski’s free-top minimum. Pages 17–19 show that $\alpha(kn)\lt\alpha(n)$ for every integer $k\ge2$ and that there are at least a constant times $\frac{n}{\log n}$ strict drops between $n$ and $2n$. The comparison also holds from $n$ to $m>n$ whenever $k=\lceil\frac{m}{n}\rceil$ satisfies $k\log k\ge C\log n$ for an absolute $C$. For large $n$ the strict comparison also holds throughout a two-sided interval around each multiple $kn$ with $k\ge2$ (page 19). Kaczynski’s third question, whether $\alpha(n+1)\le\alpha(n)$ for every $n$, remains open here.

## Building the paper

The [TeX source](permutation-strips.tex) includes the seven TikZ drawings. To build the paper and the separate figure booklet with pdfLaTeX, run

```bash
latexmk -pdf permutation-strips.tex
python3 atlas.py
latexmk -pdf permutation-strips-figures.tex
```

The second command regenerates the booklet source from the paper, keeping the drawings and captions identical.

## Lean verification

The [default certificate](PermutationStrips.lean) proves the logarithmic area bounds, including the two lower leading constants, and the sharp projection theorem. Lean uses $\beta$ for the free-top minimum and $\alpha$ for the permutation minimum.

The [manuscript corollary](PermutationStrips/Manuscript.lean) specializes the moment estimate to a list of exactly $k$ paths of depth $k$, each with at most $e^{8k}$ squares, and bounds their weighted mean by $\frac{2817}{k}$ at every interior height. It is included in the default build.

Some formal arguments use different proof routes and local constants from the manuscript. The path-necessity statements concern $u\ge16$, while the manuscript allows $u\ge8$. The comparisons for Kaczynski’s third question are proved only in the paper. The [verification record](verification/README.md) gives the detailed coverage and build results.

With the pinned Lean toolchain installed, run

```bash
lake exe cache get
lake build
```

The certificate includes a transitive axiom check allowing only `propext`, `Classical.choice` and `Quot.sound`.

The Lean certificates are produced by LLMs.
