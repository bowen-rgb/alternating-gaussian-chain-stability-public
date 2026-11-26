# Nonlinear stability on the infinite chain

Use the [unit-gap normalization and symbol](even-periods.md). For a finitely supported real displacement $u$ on $\mathbb Z$, define the total energy change by
$$
\mathcal E_t(u)=2\sum_{i\in\mathbb Z}\sum_{j\ge1}(-1)^{j+1}
[f_t(j+u_{i+j}-u_i)-f_t(j)] .
$$
Write $\nabla u_i=u_{i+1}-u_i$, $\Delta_j u_i=u_{i+j}-u_i$. If $\|\nabla u\|_\infty\le1/2$, the arguments in pairwise Taylor expansions lie in $[j/2,3j/2]$. Every derivative of $f_t$ on this interval is bounded by a polynomial in $j$ times $e^{-tj^2/4}$ for fixed $t>0$. This ensures absolute convergence of the expansions and of the total energy difference. For the energy difference itself, use the first-derivative majorant and $\sum_i|\Delta_j u_i|\le j\|\nabla u\|_1$ from telescoping. The right-hand side is finite for finite support and is summable in $j$ against the derivative majorant. The linear term vanishes by telescoping. The quadratic term is one half of the Hessian form, with multiplier $2D(t,\theta)$. For $p\ge1$, the telescoping sum and Hölder's inequality give $\sum_i|\Delta_j u_i|^p\le j^p\sum_i|\nabla u_i|^p$. The same estimate holds for periodic sequences with sums over a cell.

## Strict local minimality above the infinite threshold

If $t>t_\infty$, the $K$ bound implies $D(t,\theta)\ge w_2(t)K(t,1)(1-\cos\theta)$. Parseval's identity bounds the quadratic energy from below by $w_2(t)K(t,1)\|\nabla u\|_2^2$. The third-order remainder is bounded in absolute value by a finite constant times $\|\nabla u\|_\infty\|\nabla u\|_2^2$, using the $p=3$ telescoping bound and the Gaussian derivative majorant. For sufficiently small $\|\nabla u\|_\infty$, therefore, the energy is strictly positive for each nonzero finitely supported $u$. The identical estimates for the total energy change of a periodic cell give a neighborhood in the maximum gap change independent of its even period. Below $t_\infty$ there is a finitely supported negative quadratic direction by the symbol argument.

## Nonlinear instability at the infinite threshold

At $t=t_\infty$ the quadratic energy is nonnegative and bounded above by a constant times $\|\nabla^2 u\|_2^2$, by $D(t_\infty,\theta)=O((1-\cos\theta)^2)$ and Parseval. Let
$$
 B(t)=\sum_{j\ge1}(-1)^{j+1}j^2f_t''(j)=w_2(t)K(t,1).
$$
The cubic moment $C(t)=\sum_{j\ge1}(-1)^{j+1}j^3f_t'''(j)$ equals $-2B(t)+2tB'(t)$. To see this, differentiate $\sum_j(-1)^{j+1}j^2 f_t''(\lambda j)=\lambda^{-2}B(t\lambda^2)$ at $\lambda=1$. In particular $C(t_\infty)=2t_\infty w_2(t_\infty)K_t(t_\infty,1)>0$.

Choose a smooth compactly supported real $\phi$ with $\int(\phi')^3<0$. For example, take a nonzero smooth nonnegative $h$ supported inside $(0,1)$ and set $\phi'=-2h(2x)+h(x-2)$. Its integral is zero, and its cube integrates to $-3\int h^3$. For integers $M\to\infty$, set $u_i=a_M\phi(i/M)$ with $a_M=M^{-3/4}$. These displacements have finite support, $\|u\|_2=O(a_M\sqrt M)\to0$, and $\|\nabla u\|_\infty=O(a_M/M)$. The quadratic energy is $O(a_M^2 M^{-3})$ since $\|\nabla^2 u\|_2^2=O(a_M^2 M^{-3})$. By Taylor expansion of the smooth profile and Riemann summation, for each fixed $j$
$$
\frac{M^2}{a_M^3}\sum_i(\Delta_j u_i)^3\longrightarrow j^3\int(\phi')^3 .
$$
The telescoping bound gives $O(j^3)$ on the absolute scaled sums, so the Gaussian cubic coefficients permit dominated convergence. The cubic term of the energy is therefore
$$
\frac{a_M^3}{3M^2}\left(C(t_\infty)\int(\phi')^3+o(1)\right).
$$
The fourth-order remainder is $O(a_M^4M^{-3})$ by the $p=4$ bound. Both quadratic and remainder estimates are of smaller order than $a_M^3M^{-2}$, since $a_MM\to\infty$. The energy is strictly negative for sufficiently large $M$. This proves nonlinear instability at the infinite threshold even in the displacement $\ell^2$ norm. It coexists with strict local minimality at that parameter for every fixed even cell. The neighborhoods for finite cells need not be uniform there.

## A period-independent metastability range

Let $s_d$ be the [unique antipodal dipole crossing](dipole-comparison.md). The rational bracket gives $s_d/16>6/5>t_\infty$. For $t_\infty<t<s_d/16$, the strictly ordered four-particle trial from that comparison, rescaled to mean gap 1, has lower energy per particle at the same mean gap. It repeats in every cell of period a multiple of four and preserves alternation. All such cells have strict local minimality at the uniform chain by the uniform gap estimate.

On the infinite chain one can place $M$ copies of this trial into a finite block and use zero displacements outside it, since the first site of the trial is undisplaced and the displacement pattern has period four. The cyclic gaps remain positive, including at the joins. For interactions of index separation $j$, the total change differs from $4M$ times the corresponding energy-per-particle difference of the repeated trial only for pairs crossing the two endpoints, or for terms with reference indices outside the block and endpoints inside it. The number of exceptional pairs is at most $4j$; each difference is bounded by a constant times a Gaussian in $j$, because all displacements are uniformly bounded and the finitely many small $j$ admit a constant bound. The summed discrepancy is $O(1)$ as $M\to\infty$. For large $M$ the compactly supported trial has strictly negative energy. Thus the infinite uniform chain is a strict local minimum in maximum gap strain among compactly supported displacements, with compactly supported competitors of lower energy outside that neighborhood throughout the stated range.

For a finite even period of the form $N=4M+2$, fill the first $4M$ sites with this trial and place two undisplaced sites at the end. The same crossing-pair argument, counting at most $O(j+1)$ exceptional terms per separation $j$, gives total energy change $4M$ times the four-site per-particle change plus $O(1)$. Thus for each fixed parameter in the common range, all sufficiently large even periods admit a strictly better configuration.
