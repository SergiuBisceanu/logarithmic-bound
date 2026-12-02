# Permutation strips and sharp Favard decay

[Paper (PDF)](permutation-strips.pdf) · [TeX source](permutation-strips.tex) · [Lean certificate](PermutationStrips.lean)

## A digested overview

For the $n$ parallelograms obtained by matching the equal subintervals of the two horizontal edges of the unit square, we prove that the minimum area of their union is of order $\frac{1}{\log n}$, as conjectured by Kaczynski.

In his 1998 letter, Kaczynski allowed each top interval to slide independently. The same upper bound holds even if the top intervals have to partition their edge. What makes such a matching possible?

Join a point $a$ on the bottom edge to a point $b$ on the top. At height $t$ the segment passes through $(1-t)a+tb$. So we can record a whole strip by a square $I\times J$ of endpoint pairs. Its horizontal section is the shadow of that square under the map $(a,b)\mapsto(1-t)a+tb$. Integrating section lengths in height gives the area of the strips.

Now divide each half of the edge into pairs of short intervals. Exchange the first interval of each pair with its mate half a unit away. Leave the second intervals and the two remainders fixed. At height $t$ a moving interval has travelled $\frac{t}{2}$. Vary the interval width and it slides past one stationary neighbour, then the next.

Put the same finer matching inside each strip. A moving strip and its stationary neighbour now carry two translates of the same section $F$, measured in units of strip width. How much does their union save? Each pair of points $x\lt y$ in $F$ meets at just one shift, $s=y-x$. Counting pairs gives

```math
\int_0^1 |F\cap(F+s)|\,ds=\frac{|F|^2}{2}.
```

Thus a section of length $X$ loses a constant times $X^2$ on average over useful widths. After $k$ such steps its mean length is of order $\frac{1}{k}$ or smaller. Different heights need different widths. The paper chooses a list of paths, each a sequence of slides, giving extra weight to heights where previous paths left long sections. A small copy of every path goes into a single matching. Its section at each height is bounded by the mean over the list.

Insert these matchings and their reflections at successively finer scales. Every vertical and horizontal line through the unit square meets every stage, hence meets the compact limit. In every oblique direction the shadows shrink to length zero. The limit has Hausdorff length one, distributed uniformly on both coordinate axes. Matching its occupied grid squares gives the permutation strips in the abstract.
