# Individual mode crossings

The [stability boundary](even-periods.md) is governed by the first pair of nonzero Fourier modes. The following extends the classification to all angles. Each $0<\theta<\pi$ has exactly one zero of $D(t,\theta)$ as $t$ increases from zero to infinity, changing sign from negative to positive. Its threshold strictly decreases with $\theta$. The mode $\pi$ has positive curvature at all $t>0$. This also classifies each sampled mode of an even finite period.

The strict derivative bounds for $K$ already give these ordering and crossing properties on $t\ge4/5$. To cover $t\le4/5$, use $y=1/2-\theta/(2\pi)$, $\beta=\pi^2/t>12$, and
$$
H(\beta,y)=e^{\beta/4}[F_t(y)-F_t(1/2)]
$$
so that $D$ has the opposite sign. The original low-parameter estimate gives $H>0$ for $1/4\le y\le1/3$.

## Angles corresponding to $1/3\le y<1/2$

Set $u=1-2y\in(0,1/3]$, $v=\beta/4\ge3$. Group the $k=0,-1$ terms of $F_t(y)$ into a pair. Relative to the corresponding midpoint pair $(1/2)e^{-\beta/4}$, its ratio is
$$
J(v,u)=\tfrac12(1-u)^2e^{v(2u-u^2)}+\tfrac12(1+u)^2e^{-v(2u+u^2)}.
$$
It strictly increases in $v\ge3$: the required inequality is $4vu>\log[((1+u)/(1-u))^2(2+u)/(2-u)]$. This logarithm vanishes at $u=0$ and has derivative $4/(1-u^2)+4/(4-u^2)<12$ for $u\le1/3$.

At $v=3$ the product $e^{3u^2}J(3,u)$ is $(1+u^2)\cosh(6u)-2u\sinh(6u)$. Its coefficient of $u^{2k}$ is
$$
\frac{6^{2k}}{(2k)!}\frac{4k^2-26k+36}{36}.
$$
The first coefficients are 1, 7, 0, with the coefficients at $k=3,4$ negative and all later coefficients positive. The magnitudes of those two negative coefficients are less than 11 and 5, respectively. Hence the product exceeds $1+(7-11/81-5/729)u^2>1+6u^2$. On the other hand $e^{3u^2}\le1/(1-3u^2)\le1+(9/2)u^2$, by comparison of power series and $u^2\le1/9$. Thus $J(v,u)>1$.

Each remaining image pair is centered at a distance $k+1/2$ for $k\ge1$, with endpoints differing symmetrically from that center. The function $x^2e^{-\beta x^2}$ is strictly convex for $x\ge1$, since its second derivative is $(4\beta^2x^4-10\beta x^2+2)e^{-\beta x^2}$. The endpoints of these pairs are above 1 for the present $y$. Each pair therefore contributes at least its midpoint-pair value. This proves $H>0$ for $1/3\le y<1/2$.

## Angles corresponding to $0<y<1/4$

Write $H=y^2e^{\beta(1/4-y^2)}+S-M$, where $S$ collects the nonzero images of $F_t(y)$ after multiplication by $e^{\beta/4}$, and $M=e^{\beta/4}F_t(1/2)$. Here $M\ge1/2$ and $\partial_\beta M\le0$. Uniformly for $0\le y\le1/4,\ \beta\ge12$, both $S$ and $|\partial_\beta S|$ are less than $1/20$. Indeed for $j\ge1$ each distance $|\pm j+y|$ is at least $j-1/4$. For $p=2,4$ the majorants $x^p e^{-12(x^2-1/4)}$ decrease for $x\ge3/4$. Bound each two-sided tail by twice its first majorant term times $1/(1-1/100)$, since the consecutive ratio is at most $30e^{-30}<1/100$. The first term is at most $(3/4)^p/40$ by $e^{15/4}>40$. These bounds account for the factor $x^2(x^2-1/4)$ in the parameter derivative. Thus, whenever $H=0$,
$$
\partial_\beta H>(3/16)(1/2-1/20)-1/20>0 .
$$
For every fixed $y>0$ the first term tends to infinity as $\beta\to\infty$, whereas $M$ remains bounded. So as a function of $\beta$ every zero in this range is simple and increasing, and at most one can occur.

For the angle ordering at fixed $\beta$, the first term as a function of $y$ is strictly increasing before $1/\sqrt\beta$ and decreasing after it. Its value at $y=1/4$ is at least $e^{9/4}/16>9/16$, whereas $M<9/16$ by the midpoint bound. At any zero in $(0,1/4)$ the first term is at most $M$, so $y$ must be in the strictly increasing branch. The other terms $S$ increase with $y$ on this interval since each pair at $j\pm y$ is a symmetric sum of a strictly convex function there (use $\beta x^2\ge12(3/4)^2$). Hence every zero has $\partial_yH>0$. At $y=0$, $H<0$ by the same tail bound or the positive $\pi$ curvature. At $y=1/4$, $H>0$. Thus there is a unique angular sign boundary in $(0,1/4)$ for each $\beta$ in this range.

Combining with the strict derivative bounds for $K$ on the overlapping endpoint $t=4/5$ proves the individual threshold and the strict angular ordering. For fixed $0<\theta<\pi$, all signs at sufficiently small $t$ are negative by the leading image, and all signs at sufficiently large $t$ are positive by the uniform estimate for $K$. A zero below the overlap changes sign in the same direction as any zero above it, since $\beta$ decreases with $t$. At a given mode's zero every larger angle is strictly positive and every smaller nonzero angle is strictly negative, by the angular boundary or by $K_z<0$.

At $\theta=\pi$ the threshold curve has limiting value zero. For each fixed $t>0$, $D(t,\pi)>0$ and continuity in $\theta$ gives positive curvature at nearby angles. Their thresholds therefore lie below $t$. The angle zero corresponds to translation for every $t$, and the small nonzero angles have a threshold limit given by the zero of the divided dispersion at $z=1$.
