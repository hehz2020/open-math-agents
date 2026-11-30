# Global localization of the variance-maximizing bin count for multinomial total variation

Hengzhi He · Research manuscript prepared with Codex · November 30, 2026

## The result

Let $(X_1,\ldots,X_n)$ have the multinomial distribution with $N$ trials and equal probabilities $1/n$. Define
$$
 T_{N,n}=\sum_{i=1}^{n-1}|X_i-X_{i+1}|,\qquad V(N,n)=\operatorname{Var}(T_{N,n}).
$$

**Theorem.** There are constants $0<c\le C<\infty$ and $N_0$ such that, for every integer $N\ge N_0$, the maximum of $V(N,n)$ over integers $n\ge2$ is attained, and every maximizing $n$ satisfies $c\sqrt N\le n\le C\sqrt N$.

Banić and Elezović proved a local expansion on compact intervals of $n/\sqrt N$ in Theorem 4.10 of Part 5 of their series. Their open question is whether a *global* maximizer can escape those intervals. We compare fixed-sample edge covariances to a single Poisson function. We bound this function by Fourier inversion at high intensity and by a reproducible rational certificate on a compact interval. The certificate is included as [verify_occupancy.py](verify_occupancy.py). The mathematical proof uses that finite computation. The accompanying Lean files verify individual steps.

## The variance gap and the maximizing sequence

Write $t=N/n$. For independent $Z_1,Z_2,Z_3\sim\operatorname{Pois}(t)$, put
$$
 P_t=\operatorname{Var}|Z_1-Z_2|,\quad
 Q_t=\operatorname{Cov}(|Z_1-Z_2|,|Z_1-Z_3|),\quad
 p_0=\Pr(Z_1=Z_2),\quad F(t)=(P_t+2Q_t)/t-4p_0^2 .
$$
Set $A=1-2/\pi$, $B=(2/\pi)(\sqrt3/2+\pi/12-1)$,
$S=2A+4B=8/3+(4\sqrt3-12)/\pi$ and $C_1=2A+8B>0$.

The finite-sample comparison below proves that for $n\ge16$ and $t\ge1$,
$$
 V(N,n)/N=F(t)-(P_t+4Q_t)/N+O(1/N)
$$
with an absolute error constant. The endpoint penalty is bounded above and below by positive multiples of $t$ for large $t$. Indeed $Q_t=\operatorname{Var}(E[|Z_1-Z_2|\mid Z_1])$ lies between zero and $P_t$ by the law of total variance, and $P_t\le E[(Z_1-Z_2)^2]=2t$. The one-dimensional Fourier calculation below gives $P_t/t=2-m^2/t\to2-4/\pi>0$, where $m=E|Z_1-Z_2|$. These observations give all the endpoint estimates needed for global localization.

The large-intensity calculation below gives constants $0<c_0<C_0$ such that $c_0/t\le S-F(t)\le C_0/t$ for $t\ge400$. For the upper bound on the loss, its Fourier approximation error is two-sided and its order-$1/t$ coefficient is bounded uniformly. The one-edge error is $O(t^{-2})$: the derivative obtained in the Fourier section has magnitude $4(p_0-p_1)^2$, and, with $p_1=\Pr(Z_1-Z_2=1)$,
$$
 p_0-p_1=\int_{-\pi}^{\pi}(1-\cos u)e^{-2t(1-\cos u)}\,\frac{du}{2\pi}=O(t^{-3/2}).
$$
Thus along $n,t\to\infty$, for fixed positive constants $c_2,C_2$,
$$
 c_2(1/n+1/t)-O(1/N)\ \le\ S-V(N,n)/N\
 \le C_2(1/n+1/t)+O(1/N).
$$
In particular $n=\lfloor\sqrt N\rfloor$ gives $V/N\ge S-O(N^{-1/2})$. If $n/\sqrt N\to0$ or $n/\sqrt N\to\infty$ while both $n,t$ tend to infinity, then $\sqrt N(1/n+1/t)\to\infty$. Such a sequence eventually loses to this benchmark.

Three boundary cases complete the argument.

1. **Fixed $n$.** Let $M\sim\operatorname{Pois}(N)$ be independent of an iid sequence of uniform bin labels. Construct $T_{N,n}$ and $T_{M,n}$ from prefixes of this sequence. Conditionally on $M$, the signed count difference at any edge changes by a sum of $|M-N|$ centered increments of variance $2/n$, up to an overall sign. The reverse triangle inequality for absolute values and Cauchy–Schwarz over the $n-1$ edges give
   $$
   E[(T_{M,n}-T_{N,n})^2]\le \frac{2(n-1)^2}{n}E|M-N|\le 2n\sqrt N .
   $$
   Centering is an orthogonal projection in $L^2$, so the standard deviations divided by $\sqrt N$ differ by at most $\sqrt{2n}\,N^{-1/4}$. Poisson splitting makes the $n$ bin counts for the random prefix independent $\operatorname{Pois}(t)$ variables. Its variance divided by $N$ is exactly $(P_t+2Q_t)/t-(P_t+4Q_t)/(nt)$. As $N\to\infty$ with $n$ fixed, the first term tends to $S$, since it equals $F(t)+4p_0^2$, while the second term has limit inferior at least $(2-4/\pi)/n>0$. Both normalized standard deviations are bounded, so the difference of their squares tends to zero as well. This gives a strict asymptotic gap below $S$ for each fixed $n$, including $n=2$.
2. **$n\to\infty$, $t\to t_0\in(0,\infty)$.** The exact disjoint covariance formula below gives $V(N,n)/N\to F(t_0)$. For $t_0\in[1/64,400]$ the finite certificate gives $F(t_0)\le 1.052259116<S$. The Fourier estimate covers $t_0\ge400$. For $t_0\le1/64$, the next bound gives $F(t_0)\le48t_0\le3/4$.
3. **$t\to0$.** Delete one ball and keep the other $N-1$ balls fixed. Inserting the ball changes $T$ by at most two. If its bin is interior and its bin and two neighbors were empty, it adds exactly two. Two independent resampled locations give the same value unless at least one hits an endpoint or lies within distance one of another ball. This exceptional event has probability at most $2(2+3(N-1))/n$. The squared change is at most $16$. The Efron–Stein inequality yields $V(N,n)/N\le16(3N-1)/n$, which tends to zero.

For each fixed $N\ge2$ this last bound implies $V(N,n)\to0$ as $n\to\infty$. At $n=2$ the outcomes $(N,0)$ and $(N-1,1)$ have different statistics and positive probabilities. Hence the maximum is attained. If the asserted absolute bounds failed, one could take $N_j\to\infty$ and maximizers with $n_j/\sqrt{N_j}$ tending to zero or infinity along a subsequence. Pass to a further subsequence on which $n_j$ is constant or tends to infinity and $N_j/n_j$ has a limit in $[0,\infty]$. Every possibility was excluded above. This proves the theorem.

**Corollary (the global asymptotic constant).** For every choice of a maximizing integer $n_N$,
$$
 \frac{n_N}{\sqrt N}\longrightarrow \sqrt{C_1/\beta_1}=4.0053597405\ldots,\qquad
 \beta_1=\frac{8\sqrt3-9}{18\pi}.
$$
Indeed, the theorem places all these ratios in a fixed compact subinterval of $(0,\infty)$. Enlarge that interval to contain $\sqrt{C_1/\beta_1}$ in its interior. The uniform expansion of Banić and Elezović, Theorem 4.10, identifies the order-$N^{-1/2}$ loss there as $C_1/x+\beta_1x$, where $x=n/\sqrt N$. This continuous function has a unique minimum at $\sqrt{C_1/\beta_1}$. On the complement of any neighborhood of that point in the compact interval it exceeds its minimum by a positive amount. The uniform remainder tends to zero after multiplication by $\sqrt N$, and rounding the minimizer to the nearest admissible bin count introduces an $o(1)$ change in the rescaled loss. This proves convergence for every global maximizer. The constant and the compact-interval expansion are due to Banić and Elezović.

## An exact formula for the disjoint covariance

Write $d\tau(u)=du/(2\pi)$ on $[-\pi,\pi]$, $h(u)=1-\cos u$, $a(u)=2h(u)/n$. For signed differences $D_1,D_2$ from disjoint pairs of bins, the joint one-step characteristic function is $1-a(u)-a(v)$ and is even in each argument. The squared finite geometric sum gives $\int(1-\cos(ku))/h(u)\,d\tau(u)=|k|$ for integer $k$. Apply it to both differences, take expectations, and subtract the product of marginal expectations. Subtracting the $N$th powers of $1-a(u)-a(v)$ and $(1-a(u))(1-a(v))$ gives their absolute-value covariance
$$
 R=-\frac{4N}{n^2}\int_0^1\iint
 [1-a(u)-a(v)+s\,a(u)a(v)]^{N-1}\,d\tau(u)d\tau(v)\,ds .
$$
If $N/n\to t_0\in(0,\infty)$ and $n\to\infty$, the power tends to $e^{-2t_0(h(u)+h(v))}$ and is bounded by one for $n\ge 8$. Hence $n^2R/N\to-4p_0^2$. For the one-edge and adjacent-edge terms the local counts tend to independent Poissons, with uniformly bounded fourth moments. This proves the fixed-density limit.

## Uniform finite-sample comparison

**Uniform comparison.** For $n\ge16,\lambda=N/n\ge1$, let $P_\lambda=\operatorname{Var}|Z_1-Z_2|$, $Q_\lambda=\operatorname{Cov}(|Z_1-Z_2|,|Z_1-Z_3|)$ for independent $\operatorname{Poi}(\lambda)$ variables. Write $p_0=\Pr(Z_1=Z_2)$. There is an absolute $C$ such that
$$
\left|\frac{V(N,n)}N-\left[F(\lambda)-\frac{P_\lambda+4Q_\lambda}{N}\right]\right|\le C/N,
\qquad F(\lambda)=(P_\lambda+2Q_\lambda)/\lambda-4p_0^2.
\tag{F1}
$$
Thus $S-V(N,n)/N$ has a positive order-$1/\lambda$ bulk loss and order-$1/n$ endpoint loss, up to $O(1/N)$, whenever both scales diverge.

To show (F1), introduce for $0\le s\le1$ the finite jump measure in two dimensions with jumps $(1,0),(0,1),(-1,0),(0,-1),(1,1)$ of respective weights $1-s,1-s,1,1,s$. For one step divide all weights by $n$ and put remaining mass at $(0,0)$. Its symbol is $1+J_s/n$, with $J_s=\sum w_j(e^{iL_j}-1)$ and $L_j$ the scalar products with the frequencies. At $s=0$ this is a pair of differences from disjoint bins. At $s=1$ it is a pair oriented to give the same sign to the common bin; their absolute values are the actual neighboring edges. Let $H(s)=E_s[f(D_1)f(D_2)]$ after $N$ steps, $f(k)=|k|$. The two marginals do not change with $s$. Differentiating the finite convolution polynomial amounts to replacing one step by $n^{-1}(\delta_{(1,1)}-\delta_{(1,0)}-\delta_{(0,1)}+\delta_0)$. Replacing a second distinct step gives
$$
 H'(0)=\lambda \Pr_{0,N-1}(D_1=D_2=0),
 \quad H''(s)=4\lambda^2(1-1/N)\Pr_{s,N-2}(D_1=D_2=-1).
$$
The first formula follows because at zero the joint distribution is invariant under independent sign flips, and $(\Delta f(k)+\Delta f(-k))/2=1_{\{k=0\}}$. The second uses $\Delta^2 f(k)=2\,1_{\{k=-1\}}$. Write $R$ for the finite disjoint covariance, $Q$ for the finite adjacent covariance. Then
$$
 Q=R+\lambda \Pr_{0,N-1}(0,0)+4\lambda^2(1-1/N)\int_0^1(1-s)\Pr_{s,N-2}(-1,-1)\,ds.
$$
In the compound-Poisson model at intensity $\lambda$, with symbol $e^{\lambda J_s}$, the same expression for $Q_\lambda$ has $R=0$, no deleted steps, and multiplier 1 in place of $1-1/N$. Differentiate the absolutely convergent exponential convolution series, or use the Mecke differentiation argument in the Poisson bound.

Here are the quantitative estimates that justify the comparison. Write $d\mu$ for normalized Lebesgue measure on the Fourier square and $r^2=\theta_1^2+\theta_2^2$. Since the jump mean vanishes, Taylor's integral formula for $e^{ix}$ gives $|J_s|\le\sum w_jL_j^2/2\le 3r^2/2$. The four axial jumps imply $-\Re J_s\ge2r^2/\pi^2$, and Cauchy–Schwarz gives $|J_s|^2\le8(-\Re J_s)$. Consequently both $|1+J_s/n|$ and $|e^{J_s/n}|$ are $\le e^{-c r^2/n}$, uniformly for $n\ge16$. Taylor's formula also gives $|1+J_s/n-e^{J_s/n}|\le |J_s|^2/(2n^2)$ since $\Re J_s\le0$. Telescope the two powers and remove up to two steps. For $k=0,1,2$ and an absolute $C$,
$$
 |(1+J_s/n)^{N-k}-e^{\lambda J_s}|
 \le (C/N)e^{-c'\lambda r^2}
 (\lambda^2 r^4+\lambda r^2).
$$
Integrating this bound proves a uniform $O(1/(\lambda N))$ error for any two-dimensional local point probability and an $O(\lambda^{-1})$ bound on the point probability itself. These bounds hold in dimension one with $O(1/(\sqrt\lambda N))$ error and $O(1/\sqrt\lambda)$ mass, using independent jumps $+1,-1$. No restriction involving $n/\sqrt N$ was used.

If $p^N_j$ denotes the marginal probability for the signed one-edge difference after $N-1$ steps, the exact identity in the multinomial model is $m_N=E|D_N|=2\lambda(p^N_0+p^N_1)$. It follows by writing $E[D_N\operatorname{sign}D_N]$ as the sum of the $N$ expectations with one increment distinguished. Poisson summation by parts yields $m_\lambda=2\lambda(p_0+p_1)$ in the Poisson model. Thus $m_N-m_\lambda=O(\sqrt\lambda/N)$; both means are $O(\sqrt\lambda)$. Using $E D_N^2=E D_{\rm Pois}^2=2\lambda$ shows $P-P_\lambda=O(\lambda/N)=O(1/n)$.

For the disjoint covariance from the preceding section the integrand uses the base $B=1+J_0/n+u\,a(\theta_1)a(\theta_2)$, $a(x)=2(1-\cos x)/n$. For $n\ge16$, $0\le B\le\exp(-c r^2/n)$, and the change of base $u\,a(\theta_1)a(\theta_2)$ is $O(r^4/n^2)$. The same telescoping comparison shows
$$
 \frac{n^2 R}{N}=-4\int e^{\lambda J_0}\,d\mu+O(1/(\lambda N))=-4p_0^2+O(1/(\lambda N)).
$$
In particular $R=O(1/n)$. Finally use the two-dimensional local probability comparison in the displayed formula for $Q$: the $H'(0)$ error is $O(1/N)$; the double derivative local error is $O(\lambda/N)$, and the missing factor $1/N$ costs $O(\lambda/N)$. Together with $R$ this gives $Q-Q_\lambda=O(1/n)$. The exact multiplicities of the linear edges give
$$
 V=(n-1)P+2(n-2)Q+(n-2)(n-3)R.
$$
All errors are $O(1)$ in unnormalized $V$, including the $O(n)$ discrepancy of the disjoint coefficient from $n^2$. This proves (F1).


## The large-intensity gap

Throughout this note $X,Y,Z$ denote iid Poisson variables of intensity $t$.
Write $g(x)=E|x-Y|$, $m=Eg(X)$, $p_0=P(X=Y)$, and
$$
 F(t)=2-(m^2/t)+2\operatorname{Var}(g(X))/t-4p_0^2.
$$
The preceding sections identify this function as the proportional-occupancy limit.

### Reduction to a shifted planar local probability

Let $C,A,B$ be independent Poisson variables of means $st,(1-s)t,(1-s)t$.
Set $U=C+A, V=C+B$, and $H(s)=E[g(U)g(V)]$.
On differentiating the three generating series in their means using
$$
 (d/d\mu) E_{P_\mu} h(Z)=E_{P_\mu}[h(Z+1)-h(Z)],
$$
one obtains $H'(s)=t E[\Delta g(U)\Delta g(V)]$.
Indeed the joint increment from $C$ less the two single increments from $A,B$ is the product of the separate increments. Repeating gives $H''(s)=t^2 E[\Delta^2g(U)\Delta^2g(V)]$. Differentiation on the interior and one-sided extension to the endpoints follow by absolute, locally uniform convergence of the exponential series, since $g(x)\le x+t$. In particular $H(1)-H(0)=\operatorname{Var}(g(X))$, $H'(0)=t p_0^2$ by symmetry, and $\Delta^2 g(u)=2P(Y=u+1)$.
Thus for fresh independent $Y,Z$,
$$
 \operatorname{Var}(g(X))/t-p_0^2
 =4t\int_0^1(1-s)p_s\,ds,\qquad
 p_s=P(U-Y=V-Z=-1).
$$

### Fourier estimate

Let $S=\begin{pmatrix}2&s\\s&2\end{pmatrix}$.
For $l=(u,v)$ write $r^2=l^TSl$ and $z=u+v$.
After Fourier inversion and changing the original frequency to $l/\sqrt t$, the normalized probability $2\pi t\sqrt{4-s^2}\,p_s$ is
$$
 \frac{\sqrt{4-s^2}}{2\pi}\int_{[-\pi\sqrt t,\pi\sqrt t]^2}
 \exp\{t\textstyle\sum_j w_j(\cos(L_j/\sqrt t)-1)\}\cos(\psi)\,du\,dv ,
 \quad \psi=z/\sqrt t+t\sum_jw_j\sin(L_j/\sqrt t).
$$
Here $L_j=u,v,-u,-v,u+v$ respectively have weights $1-s,1-s,1,1,s$.
Set $k_j=\sum_h w_h L_h^j$; then $k_1=0,k_2=r^2$. Every $|L_h|\le r$ since the squared dual norms of the coordinates and their sum are $2/(4-s^2)\le2/3$ and $2/(2+s)\le1$, respectively. In particular $\sum_h w_h|L_h|^j\le r^j$ for $j\ge2$. The ball $r\le\sqrt t$ lies within the Fourier square.

On this ball, compare the integrand with
$$
 e^{-r^2/2}\left[1+(k_4/24-b^2/2)/t\right],\qquad
 b=z-k_3/6,\quad B=r+r^3/6 .
$$
Writing the real exponent as $-r^2/2+\delta$, elementary Taylor inequalities give
$$
 0\le\delta\le r^4/(24t)\le r^2/24,\quad
 |\delta-k_4/(24t)|\le r^6/(720t^2),
 \qquad |\psi-b/\sqrt t|\le r^5/(120t^{3/2}).
$$
The cubic remainder for the sine also gives $\sqrt t\,|\psi|\le B$, and $|b|\le B$.
For the exponential use $|e^a-1-a|\le e^a a^2/2$ for $a\ge0$. For cosine use $|\cos a-1+a^2/2|\le a^4/24$ and $1-\cos a\le a^2/2$. The mixed term $(e^\delta-1)(\cos\psi-1)$ is bounded by $e^\delta (r^4/24)B^2/(2t^2)$.
It follows that the weighted integral error on the ball is at most
$t^{-2} E[e^{r^2/24}P(r)]$, where the expectation is for $l\sim N(0,S^{-1})$, and
$$
 P(r)=r^8/1152+r^6/720+B^4/24+Br^5/120+r^4B^2/48
 =r^{12}/31104+7r^{10}/5184+31r^8/1920+7r^6/120+r^4/24.
$$
The radial density is $r e^{-r^2/2}$. Using $E[e^{r^2/24}r^{2j}]=(12/11)^{j+1}2^j j!$, the constant is $2478908736/97435855<26$.

For the part of the Fourier square where $r>\sqrt t$, ignoring its diagonal jump and using $1-\cos x\ge2x^2/\pi^2$ for $|x|\le\pi$ gives a modulus bound $e^{-2r^2/(3\pi^2)}$. Indeed $2-s\ge1$ and $r^2\le3(u^2+v^2)$.
Its normalized integral over the outer disk is at most $(3\pi^2/4)e^{-2t/(3\pi^2)}$.
The integral of the Gaussian comparison, over *all* $r>\sqrt t$, in absolute value is at most $E[r^6 1_{r>\sqrt t}]=e^{-t/2}(t^3+6t^2+24t+48)$: for $r\ge20,t\ge400$, $1+r^4/(24t)+B^2/(2t)\le r^6$.
Each outer bound is less than $1/(2t^2)$ for $t\ge400$ by multiplying by $t^2$, checking $t=400$, and observing that both products decrease. Therefore
$$
 \left|2\pi t\sqrt{4-s^2}\,p_s-1-R(s)/t\right|<27/t^2,
 \qquad R(s)=E[k_4/24-b^2/2].
$$

To evaluate $R$, under the comparison Gaussian the independent variables $z=u+v,w=u-v$ have variances $2/(2+s),2/(2-s)$. One has $k_3=3s z(z^2-w^2)/4$,
$k_4=(2-s)(z^4+6z^2w^2+w^4)/8+sz^4$.
Substitute these into the expectation and replace each even monomial $z^{2i}w^{2j}$ by $(2i-1)!!(2j-1)!![2/(2+s)]^i[2/(2-s)]^j$, giving
$$
 R(s)=-\frac{6(s^2-2s+2)}{(2-s)^2(2+s)^3}\le-1/6.
$$
The last denominator is maximal at $s=2/5$, where its value is less than 36; its numerator has magnitude at least 6. Since $1/6-27/400>0.099$, uniformly for $s\in[0,1],t\ge400$,
$$
 2\pi t\sqrt{4-s^2}\,p_s \le 1-0.099/t.
$$

### Completion of the Poisson tail bound

The one-edge bracket obeys $2-m^2/t-2p_0^2<2-4/\pi$. Indeed write $a=e^{-2t}I_0(2t), b=e^{-2t}I_1(2t)$. By the Skellam law and Bessel recurrence $p_0=a,m=2t(a+b)$; differentiation gives $[4t(a+b)^2+2a^2]'=-4(a-b)^2$ and its limit is $4/\pi$. For the limit, inserting $u=x/\sqrt t$ into the Fourier integrals for $a$ and $b$ gives $\sqrt{t}\,a,\sqrt{t}\,b\to1/\sqrt{4\pi}$ by dominated convergence.
Inserting the planar bound gives
$$
 F(t) < 2-4/\pi+(1-0.099/t)\frac4\pi\int_0^1\frac{1-s}{\sqrt{4-s^2}}ds.
$$
The integral equals $\pi/6+\sqrt3-2$. Thus $F(t)$ is strictly below the Gaussian limit $8/3+(4\sqrt3-12)/\pi$, by at least $0.099\,(4/\pi)(\pi/6+\sqrt3-2)/t$, for $t\ge400$.

## The compact-interval certificate

Let $t=N/n$. Write $X,Y,Z,W$ for independent Poisson random variables of mean $t$, $h(x,y)=|x-y|$, $p_k=e^{-t}t^k/k!$, $g(k,t)=\mathbb E|k-X|$, and set
$$
 m=\mathbb Eh(X,Y),\quad a=\sum_{k\ge0}p_k^2,\quad b=\sum_{k\ge0}p_kp_{k+1}.
$$
Here $a=\Pr(X=Y)$ and $b=\Pr(Y=X+1)$. The Poisson shift identity yields $m=2t(a+b)$: write $m=2\mathbb E[(X-Y)1_{X>Y}]$, and shift the two terms separately. Direct differentiation in both independent Poisson variables gives $m'=2a$, because the expected change in $h$ upon adding one to one coordinate is $a$. Similarly $a'=2(b-a)\le0$, using Cauchy–Schwarz. Elementary summation yields
$$
 g(k,t)=(k-t)(2\Pr[X\le k]-1)+2tp_k.
$$
Couple two Poisson variables at parameters $s<t$ by adding an independent Poisson increment; this proves $|g(k,t)-g(k,s)|\le |t-s|$.

### Enclosing $F(t)$ on $1/64\le t\le400$

The attached standard-library script `verify_occupancy.py` uses fixed-point arithmetic with scale $U=2^{1200}$ and parameter grid unit $1/Q=2^{-30}$. Every lower bound is rounded toward minus infinity and every upper bound toward plus infinity by integer division. There are no floating-point operations. The comparison target is $\lfloor1.05226 U\rfloor/U$.

At any dyadic endpoint $t=z/Q$, the exponential is enclosed by the partial sums of orders 95 and 96 for $e^{-t/4096}$, using monotonic decrease of the terms; twelve squarings enclose $e^{-t}$. The recurrence $p_{k+1}=p_k t/(k+1)$ then gives intervals for $p_0,\ldots,p_{K+1}$. Truncated sums of products of their lower endpoints give lower bounds for $a,b,m$. The exact expression above for $g(k,t)$ yields its interval through the Poisson CDF. We take $K=64$ for $t\le16$, and $K=2\lceil t\rceil+16$ thereafter.

For $t\in[l,r]$ within one closed integer unit interval, $m(t)\ge m(l)$, $a(t)\ge a(r)$, and $p_k(t)\le\max(p_k(l),p_k(r))$ since $p_k$ peaks at the integer $k$. In the positive variance term take the upper bound $\mathbb E(g(X,t)-c)^2$, with $c$ the computed nonnegative lower bound for $m(l)$. The endpoint enclosure for $g(k,l)$ and its 1-Lipschitz bound control the centered square on the entire interval. For $k>K$, use $p_k(r)(k+r+c)^2$. Its successive term ratio is at most
$$
 \frac{r}{K+2}\left(\frac{K+2}{K+1}\right)^2\le\tfrac12,
$$
which the script checks directly. Hence twice its first term bounds the whole tail. Divide the positive variance contribution by $l$; divide the subtracted $m(l)^2$ by $r$. Adaptive bisection accepts an interval only if this upper bound satisfies the threshold. It covers $[1/64,16]$ directly.

For $[16,400]$ use grid spacing $1/16$ with pointwise interval arithmetic and a uniform second derivative bound. Put $q_3=\mathbb E[h(X,Y)h(X,Z)]$ and $q_4=\mathbb E[h(X,Y)h(Z,W)]$, giving $F=2+(2q_3-3q_4)/t-4a^2$. For a function $f$ of $r$ independent Poisson variables, differentiate their joint mass. Writing $S$ for their total, the scores for the first and second derivatives are
$$
 (S-rt)/t,\qquad ((S-rt)^2-S)/t^2.
$$
Since $S\sim\operatorname{Poi}(rt)$, their squared $L^2$ norms are $r/t$ and $2(r/t)^2$. This also follows by inserting the first four factorial moments. Differentiation under the sum is valid for the at-most-quadratic functions here, by exponential tails locally uniformly in $t>0$.

Cauchy–Schwarz gives $0\le q_r\le2t$. It also bounds the second moment of the integrand by $\mathbb E[(h_1h_2)^2]\le\mathbb E[(X-Y)^4]=2t+12t^2\le16t^2$ for $t\ge1$. Hence $|q_r'|\le4\sqrt{rt}$ and $|q_r''|\le4\sqrt2\,r$. For $r\le4,t\ge16$, this gives
$$
 |(q_r/t)''|\le(16\sqrt2+4+1/4)/t.
$$
Since $a^2$ is the expectation of a bounded indicator in four independent variables, $|(a^2)''|\le 4\sqrt2/t$. Combining terms yields $|F''(t)|\le[5(16\sqrt2+4+1/4)+16\sqrt2]/t<158/t$. The linear interpolation error on $[l,r]$ is at most $(r-l)^2(158/l)/8$. The verifier adds this to the larger of the two certified endpoint bounds.

A standalone run on the complete interval verified 7,719 subintervals with common upper bound 1,052,259,116/1,000,000,000. This is below the Gaussian constant $8/3+(4\sqrt3-12)/\pi$. For instance, the elementary rational bounds $\sqrt3>17320508/10^7$ and $\pi>31415926/10^7$ suffice.

## References and reproducibility

- Nikola Banić and Neven Elezović (2026). *Discrete total variation under the multinomial, Part 5: cyclic total variation*, §4, Theorem 4.10 and Remark 4.11. [arXiv:2611.14735](https://arxiv.org/abs/2611.14735).
- The upstream [Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/arxiv-2611.14735.lean) was merged in [PR #97888](https://github.com/lefttosolve2/open-math-agents/pull/97888).
- Run **python3 verify_occupancy.py** with the Python standard library. Its output is **7719 intervals, verified upper bound 1052259116/1000000000**.
