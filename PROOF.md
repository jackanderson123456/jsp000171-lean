# Fixed-length progression discrepancy in Erdős problem 176

For a signing $f$ of $\{1,\dots,N\}$, write

$$
S(a,d)=\sum_{i=0}^{k-1}f(a+id).
$$

A progression is admissible if $a,d\ge1$ and $a+(k-1)d\le N$. Write $N(k,\ell)$ for the least interval length forcing some admissible progression with $|S(a,d)|\ge\ell$ in every signing, with value $+\infty$ if no such length exists.

The main estimate in this note is

$$
N(k,\sqrt{k})\le 49152 k^2\lfloor\sqrt{k}\rfloor
\le 49152 k^{5/2}\qquad(k\ge1).
$$

The threshold is exact. The floor appears in the interval length. In Lean, `Progressions.forces N k T` uses the integer condition $S(a,d)^2\ge T$, so the main theorem `Progressions.square_root` takes $T=k$. A signing on a finite interval can be extended arbitrarily away from it.

The argument combines a weighted second moment with a count of adjacent progressions whose sums differ by two. The latter count gives a gain even when a single admissible squared sum could be as large as $k-1$.

## 1. A weighted second moment on a finite interval

Extend $f$ by zero outside the interval. For the calculation allow $a\in\mathbb Z$ and $d\ge0$. Put $x_+=\max(x,0)$ and set

$$
W(a,d)=(a-kd)_+(N-a-kd)_+,\qquad c_0=1,\qquad c_d=2\quad(d>0).
$$

All weighted sums have finite support. Positive weight implies $kd<a<N-kd$, so every point used lies in the interval.

Fix $0\le i<j<k$ and put $s=j-i$. For $d\ge0$ define

$$
Q(a,d)=\left(\sum_{t=0}^{d} f(a+id+ts)\right)^2,
$$

and put $Q(a,d)=0$ for $d<0$. The endpoints of the sum are $a+id$ and $a+jd$. Deleting the first endpoint, the last endpoint and then both gives

$$
\begin{aligned}
c_d f(a+id)f(a+jd)
={}&Q(a,d)-Q(a+j,d-1)\\
   &-Q(a+i,d-1)+Q(a+i+j,d-2).
\end{aligned}
$$

For $d=0$ the right side reduces to the square of a single sign on the support of $W$. This accounts for $c_0=1$.

Multiply by $W(a,d)$, sum over $a,d$ and reindex. The resulting coefficient of $Q(a,d)$ is

$$
W(a,d)-W(a-i,d+1)-W(a-j,d+1)+W(a-i-j,d+2).
$$

To check its sign, let $P(x,y)=x_+y_+$. For $u,v\ge0$ the difference

$$
P(x,y)-P(x-u,y-v)=\min(x_+,u)y_+ +(x-u)_+\min(y_+,v)
$$

is nondecreasing in each coordinate. Take $(x,y)=(a-kd,N-a-kd)$ and $(u,v)=(k+i,k-i)$. Subtracting the same difference evaluated at $(x-k-j,y-k+j)$ gives precisely the displayed coefficient. It is nonnegative since $j\le k$.

Thus every pair $i<j$ contributes a nonnegative weighted cross term. Each of the $k$ diagonal terms contributes the full weight because every sign has square one. Expanding $S(a,d)^2$ proves

$$
\sum_{a,d}c_dW(a,d)\big(S(a,d)^2-k\big)\ge0. \tag{1}
$$

For positive steps write $B(a,d)=k-S(a,d)^2$ and let $D=\sum_{a,\ d\ge1}W(a,d)B(a,d)$. On the support of $W(a,0)$ we have $S(a,0)^2=k^2$. There are at most $N$ such starts and each weight is at most $N^2$. Hence (1) yields

$$
2D\le(k^2-k)\sum_a W(a,0)\le k^2 N^3. \tag{2}
$$

## 2. The exact square-root threshold

The case $k=1$ follows from a single sign. For $k\ge2$ take

$$
r=\lfloor\sqrt{k}\rfloor,\qquad m=8192kr,\qquad L=km,\qquad N=6L.
$$

Suppose every admissible progression has $S(a,d)^2<k$. Each such sum is an integer of absolute value at most $r$. Every positive-step contribution to $D$ is nonnegative.

For $a,d\ge1$ with $a+kd\le N$, the adjacent sums differ by $f(a+kd)-f(a)$. We claim

$$
r\big(1-f(a)f(a+kd)\big)\le 2\big(B(a,d)+B(a+d,d)\big). \tag{3}
$$

Equal endpoint signs give zero on the left. Otherwise the two sums, in increasing order, are $z,z+2$ with $-r\le z\le r-2$. For $r\ge2$, convexity gives $z^2+(z+2)^2\le r^2+(r-2)^2$. Since $k\ge r^2$, the combined deficit is at least $4(r-1)\ge r$. For $r=1$, each deficit is a positive integer. This proves (3).

Take $a$ in the $L$-element interval $I=\{2L,\dots,3L-1\}$ and $1\le d\le m$. Then $kd\le L$ and both starts $a,a+d$ lie between $2L$ and $4L$. Each factor of both weights is at least $L$.

For any fixed $a\in I$, partition $1,\dots,m$ into consecutive blocks of $k$ steps. In each block the positions $a+kd$ form an admissible progression of length $k$ and step $k$. Its sum has absolute value at most $r\le k/2$, where the last inequality follows directly for $k=2,3$ and from $\sqrt{k}\le k/2$ for $k\ge4$. Thus

$$
\sum_{d=1}^m\big(1-f(a)f(a+kd)\big)\ge (m/k)(k-r)\ge m/2.
$$

Sum (3) over these $a,d$ and multiply by $L^2$. The first and second windows each contribute at most $D$ before the factor of two on the right, since for fixed $d$ the map $a\mapsto a+d$ is injective. We obtain

$$
\frac{r m L^3}{2}\le4D,\qquad
2D\ge\frac{r m L^3}{4}
=2048kr^2L^3\ge512k^2L^3.
$$

The last inequality uses $k<(r+1)^2\le4r^2$. But (2) gives $2D\le216k^2L^3$. This contradiction proves the main estimate.

## 3. Two exponential bounds with a common base

For $k\ge2$, an integer whose square is at least $k$ has absolute value at least two. Thus the same polynomial interval length also works for threshold two. For $k\ge1$ we have $\lfloor\sqrt{k}\rfloor\le k\le2^k$ and $49152\le49152^k$, whence

$$
49152 k^2\lfloor\sqrt{k}\rfloor\le (49152\cdot 2^3)^k=393216^k.
$$

Restricting any signing of a longer interval to the initial segment preserves the conclusion. With $C=393216$, `Progressions.exponential` therefore gives both

$$
N(k,2)\le C^k\quad(k\ge2),\qquad
N(k,\sqrt{k})\le C^k\quad(k\ge1).
$$

The restriction $k\ge2$ in the first statement is necessary. The common base is convenient for the proof. [Alejandro Perez-Valseca's exponential bounds](https://github.com/alejandroperezvalseca/erdos-176/blob/70947c2e96b4250b9ef0294216f5df530a1fe716/formal/Erdos176/Exponential.lean) already give base three.

## 4. Bounds with a gap below the squared threshold

Let $k,m,T,u$ be nonnegative integers with $k\ge1$, $T\le k$, $T+u\le k+1$ and $108k^2<um$. Then

$$
N(k,\sqrt{T})\le6km.
$$

Indeed, take $L=km$ and $N=6L$. If every admissible squared sum were strictly below $T$, integrality would give $B(a,d)\ge k+1-T\ge u$ on every admissible progression. The same $I$ and steps $1\le d\le m$ now give $D\ge umL^3$ directly. This contradicts $D\le108k^2 L^3$ from (2). This proves `Progressions.gap_bound`.

In particular, if an integer $q\ge1$ satisfies $k\le q(k+1-T)$, take $u=k+1-T$ and $m=109qk$. Then $um\ge109k^2$, and `Progressions.quadratic` gives

$$
N(k,\sqrt T)\le654qk^2.
$$

For fixed $0<c<1$, choose $T=\lceil c^2k\rceil$ and $q=\lceil1/(1-c^2)\rceil$. We have $T\le k$ and $k+1-T\ge(1-c^2)k$. This recovers $N(k,c\sqrt k)=O_c(k^2)$, an order of growth already recorded in [Quadratic Bounds for Erdős Problem 176](https://github.com/thpvz1437/erdos-176-quadratic-discrepancy).

## 5. Proportional thresholds

This part uses the prior proof by **Cinna Davis with OpenAI Codex**. See the [Davis project page](https://itsdavis.com/solved-conjectures/results/erdos-176-proportional/) and [the upstream Lean file at commit 1126c1415e34680765428e289264f71c9441bffb](https://github.com/1337isnot1337/solved-conjectures/blob/1126c1415e34680765428e289264f71c9441bffb/lean/Conjectures/Erdos176Proportional.lean#L34-L63). The [upstream verification record](https://itsdavis.com/solved-conjectures/docs/verification/shared-lean-20261218/#erdos176simultaneous) lists the source digest `9589bd02c8eee340a13bd29a42d683ba4cedfea41fd138c0666d7c68a04e7fbe` for the upstream project.

For $0<\eta<1$, the upstream theorem `E176.fixed_length` gives a constant $c_\eta>0$ such that, for all sufficiently large $k$, there is a signing of the integers with every length-$k$ sum strictly below $\eta k$ in absolute value for every start and every step

$$
1\le d\le\exp\!\left(c_\eta k\sqrt{k/\log k}\right).
$$

For each fixed $C>0$, the right side eventually exceeds $C^k$. When $k\ge2$, every admissible step in an interval of length $N$ satisfies $d\le N$. Restricting the signing to that interval therefore precludes forcing if $N\le C^k$. This is the implication supplied by `E176.superexponential`. Its real-valued sign functions take only the values $\pm1$, and any interval signing extends to the integers.

For arbitrary $\varepsilon>0$, put $\varepsilon'=\min(\varepsilon,1/2)$. Forcing the larger threshold $\varepsilon k$ implies forcing $\varepsilon' k$, so for all sufficiently large $k$ every interval forcing $\varepsilon k$ has length greater than $C^k$. This rules out a fixed exponential upper bound at every positive proportion. For $\varepsilon>1$ the implication is vacuous because the threshold exceeds the largest possible sum.

## 6. Comparison at arbitrary thresholds

Let $W_2(m)$ be the least interval length forcing a monochromatic progression of length $m$ in every two-colouring. Its finiteness follows directly from Hales–Jewett. Choose a dimension $n$ forcing a monochromatic combinatorial line on the alphabet $0,\ldots,m-1$. Give each word the colour of one plus the sum of its coordinates. These indices lie in $[1,1+nm]$. As the active letter varies, the indices on the line form a progression whose positive step is the number of active coordinates. See [the formal construction](Progressions/Ramsey.lean).

For $1\le\ell\le k$ integral set $m=\lceil(k+\ell)/2\rceil$. In the first $B=W_2(m)$ positions take a monochromatic progression of length $m$. Extend it to the right to length $k$. Since $k-m\le m-1$, the extra displacement is at most $(m-1)d\le B-1$. All positions lie in $[1,2B]$. After multiplying by the first sign, the sum is at least $m-(k-m)\ge\ell$. This proves [the comparison](Progressions/General.lean)

$$
N(k,\ell)\le 2 W_2(\lceil(k+\ell)/2\rceil).
$$

The direct bound $W_2(k)$ also applies. For a real threshold between zero and $k$, positive thresholds round up because all sums are integers. The least forcing length exists throughout this range.

## Scope and credit

The estimate in Section 2 has a smaller asymptotic exponent than the [cubic exact-threshold bound in Perez-Valseca's Lean proof](https://github.com/alejandroperezvalseca/erdos-176/blob/70947c2e96b4250b9ef0294216f5df530a1fe716/formal/Erdos176/Bound.lean#L54-L65). The constants here are large. The estimates address the explicit exponential questions in [Erdős problem 176](https://www.erdosproblems.com/176) and give quantitative upper bounds in the indicated ranges. The broader request for good upper bounds leaves the target strength open. The argument does not establish an optimal order of growth across all thresholds.

OpenAI Codex developed the arguments, exposition and Lean code in Sections 1–4 and 6 under the submitting account’s project direction. Section 5 summarizes an imported result and its application. This note makes no claim of priority, independent peer review or prize eligibility.
