# Sharp Favard decay with uniform marginals

Sergiu Alexandru Bîsceanu

## Abstract

For the $n$ parallelograms obtained by matching the equal subintervals of the two horizontal edges of the unit square, we prove that the minimum area of their union is of order $\frac{1}{\log n}$, as conjectured by Kaczynski.

[Read the paper](permutation-strips.pdf) · [LaTeX source](permutation-strips.tex)

The curved mark in the margin identifies the two principal results, Theorems 1 and 2.

## Lean certificate

Lean checks the half-swap proof of Theorem 1, the compact construction and sharp angular bounds of Theorem 2, and the deduction of the strip-area upper bound from the angular theorem. [Read the Lean certificate](PermutationStrips.lean).

## A digested overview of the upper bound

Take two strips of width $\frac{1}{10}$. Blue starts at $\frac{1}{10}$ and goes straight up. Red starts at $0$ and finishes at $\frac{1}{2}$. Its left edge is at $\frac{t}{2}$ at height $t$, so at height $\frac{1}{5}$ the two sections coincide.

Now cut both ends of each strip into thirds and join bottom thirds $1,2,3$ to top thirds $1,3,2$. At height $\frac{1}{5}$ the sections still agree, gaps and all. Any matching copied into both strips would do. How much overlap survives when the copies are a little out of line?

![Two endpoint squares give two strips. A red square is enlarged, then subdivided into thirds. The red and blue sections slide past one another and two marked points meet.](figures/half-swap.gif)

The grid at left records endpoints. A dot $(a,b)$ stands for the segment from $a$ on the bottom to $b$ on the top. As the dot ranges over $I\times J$, the segments fill the strip joining $I$ to $J$. The red square is still solid when we enlarge it. The three little squares record the thirds we chose to join.

**Slide one copy past the other.** Keep the height at $\frac{1}{5}$ and vary the strip width $r$. Red’s left edge stays at $\frac{1}{10}$. Blue’s is at $r$. In strip widths their separation is $s=\frac{1}{10r}-1$. It runs from zero to one as $r$ decreases from $\frac{1}{10}$ to $\frac{1}{20}$. Write $F\subset[0,1]$ for the old section in these units. Each pair $x<y$ in $F$ meets at just one shift, $s=y-x$. Counting pairs gives

```math
\int_0^1 |F\cap(F+s)|\,ds=\frac{|F|^2}{2}.
```

Do this all along the edge. In each half alternate $m$ red intervals with $m$ blue ones, all of width $r$. Exchange each red with its mate half a unit away. Leave the blues and the two remainders fixed. For the $m$ pairs in the left half, the saving along this first slide is at least $mr\,|F\cap(F+s)|$ in length. We can fit enough pairs to have $mr\ge\frac{1}{8}$.

**One width must serve all heights.** At height $t$, the red from the nearer edge has travelled $\frac{\tau}{2}$, where $\tau=\min(t,1-t)$. The same slide occurs for $\frac{\tau}{4}\le r\le\frac{\tau}{2}$. Pick $z$ uniformly in $(0,1)$ and use $r=\frac{z^2}{4}$. This range gets probability proportional to $\sqrt\tau$, spread within a constant factor across the slide. The mean length saved is at least $c\sqrt\tau\,|F|^2$. If the old area is $A$, Cauchy–Schwarz and $\int_0^1\frac{dt}{\sqrt\tau}=2\sqrt2$ give a mean area saving of at least $c'A^2$.

There is a short way to finish with independent widths. If $a_j$ is the mean area after $j$ steps, then $a_{j+1}\le a_j-c'a_j^2$, since the mean square is at least the square of the mean. Taking reciprocals gives $\frac{1}{a_{j+1}}\ge\frac{1}{a_j}+c'$. After $k$ steps the mean area is $O(\frac{1}{k})$.

Each step multiplies the strip count by at most $\frac{2}{r}$. The mean of $\log(\frac{2}{r})$ is finite, so the mean log count after $k$ steps is $O(k)$. Some choice makes both the area and the log count at most three times their means. Thus $N\le e^{Ck}$ strips suffice. The paper chooses each width deterministically by comparing the area saved with the increase in log count.

Hall’s theorem puts the matching on the $n$-grid for an area cost of at most $\frac{2N}{n}$, since each old section interval grows by at most $\frac{1}{n}$ at either end. Take $e^{Ck}=\sqrt n$. The lower bound explains why this rate is sharp. Two strips starting $d$ cells apart overlap in area by at most $\frac{1}{nd}$. Summing over the $n-d$ pairs at each distance gives $O(\log n)$ total pairwise overlap. If $Z$ counts the strips through a point, then $\int Z=1$ and $\int Z^2$ is one plus twice the total pairwise overlap. Cauchy–Schwarz on the union gives area at least $\frac{c}{\log n}$.

**What the angles add.** Red can pass the next blue neighbour, then the next. At each meeting the same overlap integral returns. Now prescribe how much a shadow may grow as its direction approaches an axis. Choose paths one at a time, giving more attention to heights where the earlier paths left long sections. The mean over this one list meets the prescribed bound at *every* height. The paper uses its two-colour shuffle for the sharp path count. The angular note follows the half-swap through these later meetings.

With angular weight zero, Theorem 2 gives a matching whose Favard length is $O(\frac{1}{\log n})$. Strip area is at most this integral of shadow lengths, giving a second proof of the upper bound. In the endpoint picture, keep only the pairs that survive every subdivision of the compact construction. The resulting set has length one. Its shadow fills the unit interval on both coordinate axes, and in every other direction its shadow has length zero. [The angular argument](notes/angular.md)
