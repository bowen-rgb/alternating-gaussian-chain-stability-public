# Four particles

Let $x_0<\cdots<x_3<x_0+1$, with $x_{i+4}=x_i+1$, and put $\sigma_i=(-1)^i$. For $s>0$, let $G_s(x)=\sum_{j\in\mathbb Z}e^{-s(x+j)^2}$. The original directed pair energy for $f_{11}=f_{22}=-f$ and $f_{12}=f=e^{-\alpha r^2}$, after dividing the physical coordinates by their period $L$, is $E_s=1-\frac14\sum_{i,j}\sigma_i\sigma_j G_s(x_i-x_j)$, with $s=\alpha L^2$. The 1 removes the zero-image self interaction. Spatial and parameter derivatives converge locally uniformly on real $s>0$ by polynomial times Gaussian majorants. For analyticity in the positions, fix $s>0$ and take $x$ complex on a compact set. The modulus is $e^{-s(k+\mathrm{Re}\,x)^2+s(\mathrm{Im}\,x)^2}$, so the holomorphic image series converges locally uniformly.

## Spectrum and the unique threshold

At $U=(0,1/4,1/2,3/4)$, forces cancel in opposite directions by periodized evenness and $G_s'(1/2)=0$. In general the second variation is
$$
D^2E_s(X)[v,v]=-\frac14\sum_{i,j}\sigma_i\sigma_jG_s''(x_i-x_j)(v_i-v_j)^2.
$$
Let $a=G_s''(1/4)$, $b=G_s''(1/2)$. The circulant Hessian has first row $(2a-b,-a,b,-a)/2$ and spectrum in mode order $0,a-b,2a,a-b$. Translation is removed by using the zero-mean displacement slice, equivalent locally to fixing $x_0=0$. The ordered chamber is open on this slice.

Set $q=e^{-\pi^2/s}$, $c=\sqrt{\pi/s}$. The Gaussian Fourier transform gives $G_s(x)=c\sum_n q^{n^2}e^{2\pi inx}$. Define $A=\sum_{n\ge1,\ n\equiv2\bmod4}n^2q^{n^2}$ and $B=\sum_{n\ge1,\ n\text{ odd}}n^2q^{n^2}$. Evaluating the cosines gives $a-b=8\pi^2c(2A-B)$ and
$$
a=32\pi^2c\sum_{k\ge1}(-1)^{k+1}k^2q^{4k^2}.
$$
For $q\le3/5$, consecutive absolute terms of the latter series have ratio at most $4q^{12}<1$, so $a>0$.

The nonnegative coefficients of $A$ give $qA'/A\ge4$. For odd $n\ge3$, bound $(n^2-4)n^2$ by $n^4$. The ratio of the majorant terms $n^4q^{n^2-1}$ with step 2 is at most $(5/3)^4q^{16}<8q^{16}$. Thus $qB'-4B\le q[-3+81q^8/(1-8q^{16})]<0$ for $q\le3/5$ (substitute $3/5$ in the positive rational expression). Therefore $2A/B$ is strictly increasing there, with a strictly positive derivative. At zero its asymptotic equivalent is $8q^3$.

For $s\ge16$, all images in $a$ are nonnegative, and the image at distance $1/4$ gives $a\ge(s^2/4-2s)e^{-s/16}\ge(s^2/8)e^{-s/16}$. For $b$, dropping the $-2s$ part gives
$$
b\le 8s^2\sum_{k\ge0}(k+1/2)^2e^{-s(k+1/2)^2}
\le \frac{2s^2e^{-s/4}}{1-9e^{-2s}}
<\frac94s^2e^{-s/4}.
$$
The ratio uses $((k+3/2)/(k+1/2))^2\le9$ and the squared-distance increment $2k+2\ge2$. The last bound follows from $81e^{-32}<1$. Hence $b/a<18e^{-3s/16}\le18e^{-3}<1$, using the degree-five exponential partial sum at 3. Since $q(16)<3/5$ (use $\pi>3$ and $1+9/16+(9/16)^2/2>5/3$), continuity and strict monotonicity give exactly one zero $s_c\in(0,16)$, with nonzero slope. The spectrum proves a saddle below $s_c$ and a strict local minimum modulo translations above $s_c$. The saddle claim uses both the negative and positive modes.

## A rigorous interval of metastability

Use $X=(0,15/32,1/2,17/32)$, which has strictly positive cyclic gaps. Put $S_n(X)=\sum_j\sigma_j e^{2\pi i n x_j}$ and $R(X)=\sum_n q^{n^2}|S_n(X)|^2$. Then $E_s(X)=1-cR(X)/4$. The uniform chain has $S_n=4$ for $n\equiv2\bmod4$, and zero otherwise. The gaps between squares of successive positive frequencies $2,6,10,\ldots$ are at least 32. Therefore $R(U)\le32q^4/(1-q^{32})<7q$ for $q\le3/5$. For the strict inequality one can use $q^{32}\le(3/5)^{16}<1/1000$ and $32(3/5)^3=864/125$. The first mode of $X$ has $S_1=2\cos(\pi/16)$, so $R(X)\ge8q\cos^2(\pi/16)>(15/2)q$, using $\sin(\pi/16)\le\pi/16<1/4$. Thus $U$ is a strict local minimum modulo translations with a strictly better admissible competitor for
$$
s_c<s\le\pi^2/\log(5/3).
$$
The upper endpoint is a sufficient cutoff for this comparison. The argument leaves the maximal metastability interval open.

## Instability exactly at the threshold

Take $v=(1,0,-1,0)$. Along $U+uv$ the four nearest-neighbor terms reduce to two copies each of $G_s(1/4+u)$ and $G_s(1/4-u)$, with coefficient $1/2$ per term. The varying opposite pair is $-G_s(1/2+2u)/2$. Consequently
$$
E_s(U+uv)-E_s(U)=(a-b)u^2+
\frac{G_s^{(4)}(1/4)-4G_s^{(4)}(1/2)}{12}\,u^4+O(u^6).
$$
For the fourth derivative, let $A_4,B_4,C_4$ be the sums of $n^4q^{n^2}$ over positive $n\equiv2\bmod4$, odd $n$, and positive $n\equiv0\bmod4$, respectively. The numerator of the quartic coefficient divided by $2(2\pi)^4c$ is $4B_4-5A_4-3C_4$. It suffices to use $1/2<q_c< 13/25$. At $1/2$, $2A-B\le 8q^4/(1-9q^{32})-q-9q^9<0$. At $13/25$, $2A-B\ge 8q^4-q-9q^9/(1-3q^{16})>0$; the odd tail ratio beginning at 3 is at most $(5/3)^2 q^{16}<3q^{16}$. Both signs follow by rational substitution. In this interval
$$
(4B_4-5A_4-3C_4)/q
\le 4+\frac{324(13/25)^8}{1-8(13/25)^{16}}-10<0
$$
by the same majorant used above and $A_4\ge16q^4$. Hence the exactly critical uniform chain is a saddle, with quartic descent along $v$ and quadratic ascent in mode 2. Small displacements in these directions preserve strict ordering.
