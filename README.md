# Sharp Favard decay with uniform marginals

Sergiu Alexandru Bîsceanu

## Abstract

For the $n$ parallelograms obtained by matching the equal subintervals of the two horizontal edges of the unit square, we prove that the minimum area of their union is of order $\frac{1}{\log n}$, as conjectured by Kaczynski.

[Read the paper](permutation-strips.pdf) · [LaTeX source](permutation-strips.tex)

The curved mark in the margin identifies the two principal results, Theorems 1 and 2.

## Lean certificate

Lean verifies the strip-area bounds in Theorem 1 and the compact construction and sharp angular bounds in Theorem 2. [Read the Lean certificate](PermutationStrips.lean).

## A digested overview of the upper bound

The logarithmic upper bound comes from arranging at most $e^{Ck}$ strips to cover an area of $O\!\left(\frac{1}{k}\right)$. The paper chooses each shuffle deterministically according to the current matching. This digest takes a probabilistic route to the same bound, following one horizontal section through $k$ random shuffles.

Divide each horizontal edge into $2m$ equal intervals. Alternate red and blue along the bottom. On the top put all the blues first, keeping the order within each colour.

```math
\begin{array}{c|l}
\text{bottom} & R_1,B_1,\ R_2,B_2,\ \ldots,\ R_m,B_m \\
\text{top} & B_1,B_2,\ldots,B_m,\ R_1,R_2,\ldots,R_m
\end{array}
```

Join equal labels across the square. In interval widths, $R_i$ starts one place left of $B_i$ and finishes $m$ places to its right. Their left endpoints therefore differ by $(m+1)t-1$ at height $t$. All $m$ pairs line up at $t=\frac{1}{m+1}$.

Repeat any given matching inside each strip by copying its bottom and top partitions onto the two ends and joining the pieces as before. Let $F$ be the old section at height $t$. Each colour keeps its order, so its copies of $F$ have disjoint interiors and total length $\frac{|F|}{2}$. Where the pairs line up, the two colours agree, gaps and all, and the covered length is halved. At every height the saving is exactly the red-blue overlap.

To slide the two rows past each other, give each colour total width $u$ before rescaling to the square. Take $\lfloor u\rfloor$ unit intervals and add the leftover to the last. For every pair except the last, the offset in these units is now $(u+1)t-1$. Increasing $u$ by $\frac{1}{t}$ moves red past blue by one width. The reason to expect a quadratic saving is the identity

```math
\int_{\mathbb R}|F\cap(F+s)|\,ds=|F|^2.
```

Each point $x\in F$ is covered by $F+s$ precisely for $s\in x-F$, a set of length $|F|$. For the finite rows, the paper proves that if $0<t\le\frac{1}{2}$, averaging the scale $u$ uniformly over $\left[\frac{8}{t},\frac{16}{t}\right]$ saves at least $\frac{|F|^2}{64}$.

One scale must serve all heights. Draw $u\ge4$ with density $\frac{1}{u\sqrt{u}}$ and toss a fair coin to decide which edge of the outer shuffle is interleaved. The interval above has probability of order $\sqrt{t}$, and the density varies there by only a constant factor. Turning over the outer shuffle treats the upper half. The mean saving at height $t$ is therefore at least $c\sqrt{\tau}\,|F|^2$, where $\tau=\min(t,1-t)$.

Start from the whole square and let $b_j(t)$ be the mean covered length after $j$ independent shuffles. By Jensen's inequality, $b_{j+1}\le b_j-c\sqrt{\tau}\,b_j^2$. The reciprocal gains at least $c\sqrt{\tau}$ per step, so the expected area after $k$ steps satisfies

```math
\int_0^1 b_k(t)\,dt
\le \int_0^1\frac{dt}{1+ck\sqrt{\tau}}
\le \frac{2\sqrt{2}}{ck}.
```

Each shuffle multiplies the strip count by $2\lfloor u\rfloor$, and $\mathbb E\log(2\lfloor u\rfloor)$ is finite. The expected log count is therefore $O(k)$. Applying Markov's inequality to the area and the log count gives one matching with area $O\!\left(\frac{1}{k}\right)$ and $N\le e^{Ck}$ strips.

To return to the prescribed $n$-grid, pair a uniform bottom point with the point at the same relative position in its matched top interval. Both endpoint marginals are uniform, so the mass in any $r$ grid rows must meet at least $r$ columns. Hall's theorem selects a permutation of positive-mass cells. Its section at each height lies within $\frac{1}{n}$ of the old one, so extending the $N$ old section intervals by $\frac{1}{n}$ at either end covers the new section. This adds at most $\frac{2N}{n}$ to the area. Taking $k=\left\lfloor\frac{\log n}{2C}\right\rfloor$ gives $N\le\sqrt{n}$ and the claimed upper bound of order $\frac{1}{\log n}$.
