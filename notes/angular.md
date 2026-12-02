# The angular argument

There is a short way back from the angular theorem to the strip conjecture. Write $P$ for the endpoint squares of a matching. Its strip area is the integral of the section lengths. In the first quadrant put $s=\cos\theta+\sin\theta$ and $t=\frac{\sin\theta}{s}$. Then $dt=\frac{d\theta}{s^2}$, and a horizontal section of the strips has length $\frac{|p_\theta P|}{s}$. Thus

$$
 A(P)=\int_0^{\frac{\pi}{2}}\frac{|p_\theta P|}{s^3}\,d\theta
 \le \operatorname{Fav}(P).
$$

Take the grid witness of Theorem 2 with weight zero. This proves the $O(\frac{1}{\log n})$ upper bound for KC2 in one line. The proof of the angular upper bound is independent of the strip-area upper bound.

### The same red strip meets another blue

The simple construction in the [overview](../README.md#a-digested-overview-of-the-upper-bound) has more to give. Take $u\ge16$, width $r=\frac{1}{4u}$, and $m=\lfloor u\rfloor-1$ pairs in each half. At a fixed height let $\tau=\min(t,1-t)$ and let $F$ be the old section. Number the pairs from zero. Take the red that leaves the left half from the nearer edge. Red $i$ lies $2\tau u$ widths to the right of its starting position at the nearer edge. Blue $i+h$ lies $2h+1$ widths to the right of that same position. Choosing $h=\lfloor\tau u\rfloor$ leaves the displacement, in widths (braces denote fractional part),

$$
 2\{\tau u\}-1.
$$

There are $m-h$ such pairs, of total red width at least $\frac{1}{16}$, since $m\ge u-2$ and $h\le\frac{u}{2}$. Write $H(s)=|F\cap(F+s)|$. On each period the phase runs from $-1$ to $1$, so even its positive half contributes $\frac{1}{2}\int_0^1 H(s)\,ds=\frac{|F|^2}{4}$ per unit period. If $u$ is uniform on $[U,2U]$ with $\tau U\ge8$, a fraction at least $\frac{1}{2}$ of the parameter interval is accounted for by whole periods. The mean saving is therefore at least $\frac{|F|^2}{128}$, whether the nearer edge is at the top or the bottom. Now give any finite list of active heights nonnegative weights. Add their estimates before choosing the width. Some single $u$ saves at least the weighted sum of the predicted gains. This is the deterministic choice the angular proof needs.

The count fits the same budget. At stage $i$ the paper takes $U_i=16e^{Y_i}$ with $\sum_iY_i\le(1+\sqrt2)k$. A half-swap has $4m+2\le4u\le8U_i$ strips, so a path of $k$ steps has fewer than $e^{8k}$.

### From one height to every height

Write $X$ for the current section length at a fixed height and $Y$ for its successor. At a useful stage $Y\le X$ and $\mathbb E(Y\mid X)\le X-aX^2$, with $a=\frac{1}{128}$. The paper splits the useful stages in two. The first half brings the mean down to order $\frac{1}{c}$ after $c$ useful stages in total. Over the second half even a large surviving section pays for an exponential moment, because
$$
 \mathbb E\bigl(Y e^{a(j+1)Y}\mid X\bigr)\le X e^{ajX}.
$$
It follows that $\mathbb E\exp(\frac{(1+c)X_c}{256})\le2$. Later insertions can only shorten the section, so the estimate also holds for the full path, for either shuffle.

One can also dispense with a mesh of test heights in the averaging argument. Give half the mass of a probability measure $\nu$ to uniform height and put half at the midpoint. For $M$ independent paths, let $H_M(t)$ be their mean section length and $c(t)=\lfloor kw(\tau)\rfloor$ the number of useful stages there. For fixed strip counts the finitely many projected endpoints vary continuously in height and scale, so the lengths are measurable. Independence and integration give a list with
$$
 \int \exp\!\left(\frac{M(1+c(t))H_M(t)}{256}\right)d\nu(t)\le 2^M .
$$
Equivalently, choose the paths successively, at each choice at most doubling the integral.

Why does one integral see *every* height? If a path has at most $B=e^{8k}$ squares, its section length is $2B$-Lipschitz. From any height move towards the midpoint by at most $\delta=\frac{1}{kB}$. The weight can only increase and $H_M$ can fall by at most $\frac{2}{k}$. Such an interval has mass $\frac{\delta}{2}$. When the midpoint is closer, its atom alone suffices. Consequently
$$
 kw(\tau)H_M(t)\le 2+256\!\left(\log 2+\frac{\log(\frac{2}{\delta})}{M}\right).
$$
Since $\log(\frac{2}{\delta})=O(k)$, order $k$ paths work simultaneously at all interior heights, even for a weight with jumps. The paper uses the finite mesh version of this last step. Its compact witness and its matching lower bound on the number of paths use the family of shuffles specified there.

### Passing to a compact set

The packing only uses the section bounds and the count. It puts two copies of the path list in a half-shift, then inserts the reflection of this packed pattern into each of its squares. The first operation makes the diameter close to one. The second gives control in both quadrants. A new block goes inside every surviving square at each level, so the endpoint intervals still partition both axes.

For the half-swap there is one local detail to check before using the same argument for lower mass in balls. Every child has side between $r$ and $4r$, including the two remainders. Group the children into the right-moving reds, the left-moving reds and all the stationary pieces, ordered from left to right in each family. Each has total width at least $\frac{1}{8}$. Consecutive centres within a family are at Euclidean distance at most $5r$ (on the stationary diagonal the largest coordinate step is at most $\frac{7r}{2}$). In each half of a packing step the equal slots satisfy the same bounds. Scaling and reflection preserve them. For a ball centred at $z$ in the limit set $S$, with $0<R\le\operatorname{diam}S$, follow $z$ down to the first child of side at most $\frac{R}{16}$. Its parent has side $L>\frac{R}{16}$. In the units of the original square let $d=Lr$ be the narrow child width, using the corresponding grid width at a packing step. The child's family has more than $\frac{R}{512d}$ members. A consecutive group of $1+\lfloor\frac{R}{512d}\rfloor$ of them containing the child fits inside the ball. The centres travel at most $\frac{5R}{512}$, and the two corner-to-centre distances total at most $\frac{5\sqrt2 R}{32}$. Each child has mass equal to its side, so their mass is at least $\frac{R}{512}$. This recovers the local lower bound. The uniform horizontal marginal gives the upper bound $2R$.

The compact set in the [main certificate](../PermutationStrips/TheoremTwo.lean) uses the paper’s original shuffles. See also the [half-swap at one height](../PermutationStrips/HalfSwapAngular.lean), its [mean saving over a scale interval](../PermutationStrips/HalfSwapShell.lean), the [angular moment bound](../PermutationStrips/AngularBlockMomentPath.lean) and the [continuum estimate](../PermutationStrips/AngularContinuum.lean).
