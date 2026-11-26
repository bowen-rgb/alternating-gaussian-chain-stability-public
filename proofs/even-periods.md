# Spectral and nonlinear thresholds for even periods

Measure distances in units of the mean gap $\ell$. Set $t=\alpha\ell^2$, so the four-particle parameter is $s=16t$, and $s=N^2t$ for a general $N$-particle cell. The unit-gap uniform chain is $y_j=j$, with displacements $u_{j+N}=u_j$. Put $f_t(r)=e^{-tr^2}$ and $w_j(t)=f_t''(j)=(4t^2j^2-2t)e^{-tj^2}$ for $j\ge1$. Since $N$ is even, image reindexing preserves the charge signs.

## Spectrum

Counting both orientations of each pair gives the energy change
$$
E(u)-E(0)=\frac2N\sum_{i=0}^{N-1}\sum_{j\ge1}(-1)^{j+1}
   [f_t(j+u_{i+j}-u_i)-f_t(j)] .
$$
It follows that the normalized Fourier mode of angle $\theta=2\pi m/N$ has Hessian eigenvalue $4D(t,\theta)/N$, where
$$
D(t,\theta)=\sum_{j\ge1}(-1)^{j+1}w_j(t)(1-\cos j\theta).
$$
In unit-period coordinates the Hessian is multiplied by $N^2$. The $m=0$ eigenvalue is translation. Smoothness, termwise derivatives and reindexing follow from absolute convergence with Gaussian tails. The force at the uniform chain vanishes because the first-order displacement differences telescope.

For $\theta\ne0$, introduce $z=\cos\theta$ and $P_j(z)=(1-\cos j\theta)/(1-z)$, extended continuously at $z=1$. The finite geometric sum gives
$$
P_j(z)=j+2\sum_{k=1}^{j-1}(j-k)T_k(z),\qquad P_j(1)=j^2 .
$$
Here $T_k(\cos\theta)=\cos k\theta$. The squared-geometric-sum representation gives $0\le P_j\le j^2$. Using $|T_k'|\le k^2$, which follows from $|\sin k\theta|\le k|\sin\theta|$, gives $|P_j'|\le j^2(j^2-1)/6$. For $t\ge4/5$, $w_2>0$, and
$$
K(t,z)=\frac{D(t,\theta)}{w_2(t)(1-z)}
=r_1(t)-2(1+z)+\sum_{j\ge3}(-1)^{j+1}r_j(t)P_j(z),\qquad
r_j=\frac{2tj^2-1}{8t-1}e^{-(j^2-4)t}.
$$

## Two strict monotonicity estimates

Let $Q=9/20$; the degree-four exponential sum at $4/5$ with the degree-five term added gives $e^{-4/5}<Q$. For $j\ge3$ and $t\ge4/5$, the rational factor in $r_j$ is bounded above by $3j^2/10$. Its logarithmic derivative is $-2(j^2-4)/[(8t-1)(2tj^2-1)]$. Therefore
$$
0<r_j\le \frac3{10}j^2Q^{j^2-4},
\qquad |r_j'|\le\frac{31}{100}j^2(j^2-4)Q^{j^2-4}.
$$
The estimates for termwise derivatives are uniform, including at $z=\pm1$. For $r_1=(2t-1)e^{3t}/(8t-1)$, the rational factor is positive and increasing. Thus $r_1'\ge3r_1>3$, since $r_1(4/5)=e^{12/5}/9>1$, by the degree-four exponential partial sum at $12/5$.

For the $z$ derivative, the unsigned bound on the remainder after $j=2$ is
$$
\frac1{20}\sum_{j\ge3}j^4(j^2-1)Q^{j^2-4}
\le\frac{648 Q^5}{20(1-6Q^7)}<2.
$$
For the $t$ derivative, the corresponding bound is
$$
\frac{31}{100}\sum_{j\ge3}j^4(j^2-4)Q^{j^2-4}
\le\frac{31\cdot405 Q^5}{100(1-8Q^7)}<3.
$$
Indeed, $(j+1)/j$ and $((j+1)^2-d)/(j^2-d)=1+(2j+1)/(j^2-d)$ decrease in $j\ge3$ for $d=1,4$. Evaluate the polynomial ratios at $j=3$ and use a squared-exponent gap of at least 7. The final inequalities are rational. This proves $K_z<0$ and $K_t>0$ on the closed $z$-interval for all $t\ge4/5$.

## A low-parameter instability witness

Poisson summation, with Fourier transform convention $e^{-2\pi i x y}$, gives
$$
D(t,\theta)=2\pi^2\sqrt{\pi/t}\,[F_t(1/2)-F_t(y)],
\quad F_t(y)=\sum_{k\in\mathbb Z}(k+y)^2 e^{-\beta(k+y)^2},
\quad \beta=\pi^2/t,\quad y=1/2-\theta/(2\pi).
$$
This follows by applying the Gaussian second-derivative transform at the alternating frequency $1/2$ and at $y$; symmetry gives the identical contribution for $1-y$. For $0<t\le4/5$, $\beta>12$ using $\pi>31/10$. If $\pi/3\le\theta\le\pi/2$, then $y\in[1/4,1/3]$. The ratio of $F_t(1/2)$ to $(1/4)e^{-\beta/4}$ is at most $2/(1-9e^{-2\beta})<9/4$; this follows by pairing the half-integer images and bounding consecutive ratios by $9e^{-2\beta}$. In contrast the $k=0$ term of $F_t(y)$, divided by the same denominator, is at least $4y^2e^{12(1/4-y^2)}$. The logarithm is concave in $y>0$, so its minimum on the interval is at an endpoint. Both $(1/4)e^{9/4}$ and $(4/9)e^{5/3}$ exceed $9/4$, using the degree-five and degree-four positive Taylor sums, respectively. This proves $D(t,\theta)<0$ on that angle interval.

Every even $N\ge4$ admits such an angle: use $m=\lfloor N/4\rfloor$, which lies between $N/6$ and $N/4$ (check $N=4,6,8,10$, then use $N/4-1\ge N/6$). In particular $K(4/5,\cos(2\pi/N))<0$, by $K_z<0$. At the other end $K(t,z)\to+\infty$ uniformly as $t\to\infty$. For all $t>0$ the angle $\pi$ has positive curvature: for $t\ge1/2$ this follows directly from the odd $w_j$ terms. For $0<t<1/2$, $F_t(1/2)>F_t(0)$: the lower bound on $F_t(1/2)$ is $(1/2)e^{-\beta/4}$, while $F_t(0)\le 2e^{-\beta}/(1-4e^{-3\beta})$, by the consecutive term ratio. Here $\beta>12$, so the second bound is smaller. This also yields strict local minimality for the two-particle cell for every $t>0$.

## Stability threshold and its limit

For each even $N\ge4$, there is a unique boundary $t_N>4/5$ for positive definiteness modulo translations, characterized by $K(t_N,\cos(2\pi/N))=0$. Below it a negative mode exists, and mode $N/2$ is positive. At it, precisely modes $1,N-1$ are additionally zero because their cosine is largest among the nontranslation modes. Above it all nontranslation eigenvalues are positive. The [individual-mode analysis](mode-crossings.md) classifies the earlier crossings as well.

Define $t_\infty$ by $K(t_\infty,1)=0$. It exists because $K(4/5,1)<0$, and is unique by $K_t>0$. The thresholds strictly increase with even $N$ and converge to $t_\infty$ by continuity and monotonicity. The series defining $K$ extends smoothly to a neighborhood of $(t_\infty,1)$: on a bounded real neighborhood every derivative of the polynomial $P_j$ of fixed order is at most exponential in $j$, dominated by the Gaussian. The implicit function theorem and $1-\cos(2\pi/N)=2\pi^2/N^2+O(N^{-4})$ give
$$
t_\infty-t_N=
\frac{-2\pi^2K_z(t_\infty,1)}{K_t(t_\infty,1)}\,N^{-2}+O(N^{-4}).
$$
The coefficient is positive. In unit-period variables this gives $s_N=N^2t_\infty-\frac{-2\pi^2K_z}{K_t}+O(N^{-2})$.

On the infinite chain the unnormalized Hessian is the convolution operator with symbol $4D$, defined by the quadratic variation of the total energy difference on finitely supported displacements. For $t<t_\infty$ the symbol is negative on an open interval: use the low-parameter witness for $t\le4/5$ and $K(t,1)<0$ for $4/5\le t<t_\infty$. A real finitely supported negative direction exists, by taking a nonzero Fourier function in that interval and its reflection, then approximating its real inverse transform in $\ell^2$ by finite support. Above $t_\infty$ the symbol is strictly positive away from zero and comparable to $1-\cos\theta$. At $t=t_\infty$ it is strictly positive away from zero. To distinguish the normalizations, write $z=\cos\theta$ and use $K(t_\infty,z)=K_z(t_\infty,1)(z-1)+O((1-z)^2)$. Since $D=w_2(1-z)K$ and $1-z=\theta^2/2+O(\theta^4)$, the dispersion function itself is
$$
D(t_\infty,\theta)=-\frac{w_2(t_\infty)K_z(t_\infty,1)}{4}\theta^4+O(\theta^6).
$$
The quadratic energy has multiplier $2D$ and the infinite Hessian has multiplier $4D$. Their fourth-order coefficients are respectively $-w_2K_z/2$ and $-w_2K_z$, with $w_2,K_z$ evaluated at the same critical point. There is no positive $\ell^2$ spectral gap in either regime because the symbol vanishes continuously at zero.

## Nonlinear instability at every finite threshold

The four-site quartic proof is given separately. For $N\ge6$, first note $1<t_6\le t_N<t_\infty<6/5$. For the upper bound, at $t=6/5$ the first term $r_1>5$ by the degree-six exponential sum at $18/5$, and the absolute remainder after $j=2$ is bounded by $(3/10)81Q^5/(1-4Q^7)<1$. For the lower bound, $K(1,1/2)<0$: $r_1=e^3/7<81/28$, the $j=3$ contribution is at most $(3/10)9(37/100)^5\cdot4$, and the absolute tail for $j\ge4$ is at most $(3/10)256(37/100)^{12}/(1-3(37/100)^9)$. Subtracting 3 leaves a strict negative rational upper bound. Here $e^{-1}<37/100$ follows by the degree-four Taylor sum, and $e^3<81/4$ follows by summing through degree 10 and bounding the tail beginning at degree 11 by a geometric series with ratio $3/12$.

Take $u_i=\varepsilon\cos(2\pi i/N)$. The mean cubic term of each pair distance vanishes since none of the nonzero harmonics of $\sin^3$ is divisible by $N$. The mean fourth power of the sine at these phases is $3/8$, since neither 2 nor 4 is divisible by $N$. Taylor expansion thus gives, at $t=t_N$, a vanishing quadratic term followed by the quartic coefficient
$$
\frac18\sum_{j\ge1}(-1)^{j+1}f_t^{(4)}(j)(1-\cos j\theta)^2,\qquad \theta=2\pi/N .
$$
Divide the sum by $4t^2 e^{-t}(1-\cos\theta)^2$. Its $j=1$ term is $4t^2-12t+3\le-5$ for $1\le t\le6/5$. The $j=2$ term is at most $-9\cdot19 e^{-18/5}<-9/2$: use $P_2(z)=2(1+z)\ge3$, $64t^2-48t+3\ge19$, and $e^{18/5}<38$ (degree-10 partial sum plus a geometric tail starting at degree 11 with ratio $3/10$). The terms with even $j\ge4$ are nonpositive, as $4t^2j^4-12tj^2+3>0$. The positive contributions for odd $j\ge3$ are bounded above by
$$
4\sum_{j\ge3,\ j\ {\rm odd}}j^8(37/100)^{j^2-1}
\le\frac{4\cdot3^8(37/100)^8}{1-60(37/100)^{16}}<19/2.
$$
Indeed $t^2e^{-(j^2-1)t}$ decreases for $t\ge1$, and the geometric ratio follows from $(5/3)^8<60$. The quartic coefficient is strictly negative. Combined with positive curvature at angle $\pi$, this shows a saddle at every finite threshold $t_N$.
