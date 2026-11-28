# A vanishing eigenvector coordinate in Kunisky's spiked-matrix model

Working mathematical note by Hengzhi He with Codex, 28 November 2026.

Dmitriy Kunisky's Conjecture 1.19 predicts Gaussian fluctuations of the leading eigenvector of a spiked Gaussian matrix in deterministic directions perpendicular to the spike. We consider its first conclusion, with covariance prescribed by the unique dual optimizer. We construct noise for which one coordinate vanishes identically along the even dimensions while its normalized predicted variance is one. [Original conjecture, equations (34)–(35) and Conjecture 1.19](https://arxiv.org/html/2606.14687v1)

## The noise and the phase direction

Take spike strength $\theta=2$ and signal $v=e_1$. In dimension $d=2m\ge4$, identify $\mathbb R^{2m}$ with $\mathbb C^m$, let $J$ represent multiplication by $i$, and put $b=Jv$. Thus $J^T=-J$ and $J^2=-I$. Let $W$ be the real representation of a centered Gaussian Hermitian matrix. The following construction fixes the normalization. For independent standard normal entries of a real $d\times d$ matrix $G$, set
```math
W=\frac{2}{\sqrt d}\,\mathcal P(G),\qquad
\mathcal P(B)=\tfrac14(B+B^T+JBJ^T+JB^TJ^T).
```
The symmetrization and the average with conjugation by $J$ are commuting orthogonal projections for the Frobenius inner product. Thus $\mathcal P$ projects onto the space of real symmetric matrices commuting with $J$, the real representations of all complex Hermitian matrices. With $A_{ij}=2\mathcal P(E_{ij})/\sqrt d$ the Gaussian coefficients, the covariance of $\operatorname{vec}W$ has operator norm at most $4/d$.

For *every* realization and every eigenvector $w$ of $W+\theta vv^T$ with $v^Tw\ne0$, we have $b^Tw=0$. Indeed, multiplying the eigenvector equation by $w^TJ$ on the left gives $\theta (v^Tw)(w^TJv)=0$. Both $J$ and $JW$ are skew-symmetric. This identity is independent of the size of any spectral gap.

Write $f(i)$ for the coordinate paired with $i$ by the complex structure $J$, and $F$ for the corresponding permutation matrix. The pair means real and imaginary coordinates of the same complex component. A row of $W$ has independent entries, with variance $2/d$ on the diagonal, zero at its phase partner and $1/d$ elsewhere. For example, the coefficients give
```math
\mathbb E[W_{ij}W_{k\ell}]
=d^{-1}(\delta_{ik}\delta_{j\ell}+\delta_{i\ell}\delta_{jk}
       +J_{ik}J_{j\ell}+J_{i\ell}J_{jk}).
```
The same row and column properties show that $\Phi(U)=\mathbb E[WUW]$ sends diagonal matrices to diagonal matrices and that $\operatorname{diag}\Phi(U)=P\operatorname{diag}U$ for **every** complex matrix $U$, where
```math
P=(\mathbf1\mathbf1^T+I-F)/d .
```
In particular $\mathbb EW^2=I$. In odd dimensions and in dimension two, use the ordinary real Gaussian orthogonal ensemble with off-diagonal variance $1/(d+1)$ and diagonal variance $2/(d+1)$. Here $P=(\mathbf1\mathbf1^T+I)/(d+1)$ and the vectorized covariance norm is at most $2/(d+1)$. This formula includes dimension one. The covariance smallness hypothesis holds along the entire sequence. Each $P$ is symmetric, stochastic and connected as a weighted graph.

## The optimizer in the full complex semidefinite program

On the probability simplex choose a maximizer $s$ of the continuous function
```math
L(s)=\theta s_1+2\sum_i\sqrt{s_i(Ps)_i}.
```
It has full support. Otherwise connectivity gives a zero coordinate $i$ with $(Ps)_i>0$. For $s_\epsilon=(1-\epsilon)s+\epsilon e_i$, the retained terms give $L(s_\epsilon)\ge(1-\epsilon)L(s)+2\sqrt{\epsilon(1-\epsilon)(Ps)_i}$, contradicting maximality for small positive $\epsilon$. The diagonal transition entries are positive, so every $(Ps)_i>0$. Set $z_i=\sqrt{s_i/(Ps)_i}$ and $Z=\operatorname{diag}z$. Differentiating in directions $e_i-e_j$ and using the symmetry of $P$ gives a common multiplier
```math
c=\theta\mathbf1_{i=1}+z_i^{-1}+(Pz)_i .
```
Multiply by $s_i$ and sum to get $c=L(s)$. By Cauchy–Schwarz and stochasticity, $c\le\theta+2=4$, hence $z_i\ge1/4$ for every $i$.

Take any complex feasible pair $U,T$ for the block dual, so $\operatorname{tr}U=1$ and
```math
M=\begin{pmatrix}U&-T\\-T^*&\Phi(U)\end{pmatrix}\succeq0.
```
With $u_i=U_{ii}\in\mathbb R$, sum the quadratic forms on $g_i=(e_i,z_i e_i)$ divided by $z_i$. The multiplier identities give
```math
\sum_i z_i^{-1}g_i^* M g_i
=\sum_i[u_i/z_i+z_i(Pu)_i-2\operatorname{Re}T_{ii}]
=c-\theta u_1-2\operatorname{Re}\operatorname{tr}T\ge0 .
```
The diagonal pair $U=\operatorname{diag}s$, $T=\operatorname{diag}(\sqrt{s_i(Ps)_i})$ attains equality because its block matrix splits into positive semidefinite two-by-two blocks of determinant zero. Consequently every optimal pair has $Mg_i=0$ for all $i$. The two block rows give $U=TZ$ and $T^*=\Phi(U)Z$. Taking adjoints yields $U=Z\Phi(U)Z$.

To prove uniqueness, write $X=Z^{-1/2}UZ^{-1/2}$ and $B_j=Z^{1/2}A_j Z^{1/2}$, indexing the Gaussian coefficients by $j$. The equation becomes $X=\sum_j B_j X B_j$. These Hermitian $B_j$ have no common nontrivial invariant complex subspace. Indeed, the orthogonal projection onto any such subspace would commute with each $B_j$. The coefficient span contains $I$, so it would commute with $Z$, with $Z^{-1/2}$, and with all $A_j$. In the real ensemble the real symmetric matrix units have scalar complex commutant. In even dimension $d\ge4$, reorder real and imaginary components in pairs. Commutation with the coordinate-pair projectors forces a block diagonal matrix. The real symmetric off-diagonal units equate all its two-by-two blocks. The imaginary Hermitian off-diagonal units force the common block to commute with $J_2$. The original commutant is therefore the complex span of $I,J$. Since $z_1\ne z_{f(1)}$, $J$ fails to commute with $Z$. Indeed equality of these two $z$'s would give $(Pz)_1=(Pz)_{f(1)}$ and contradict the multiplier identities as $\theta>0$. Only scalar matrices remain.

For a positive semidefinite fixed point $X$, a vector in its kernel satisfies $\sum_j (B_jx)^*X(B_jx)=0$, so the kernel is invariant under every $B_j$. Every nonzero positive semidefinite fixed point is therefore positive definite. Given two positive definite fixed points, subtract the largest multiple of the second that preserves positive semidefiniteness of the first. The difference is a singular positive semidefinite fixed point and hence zero. Both original optimizers have trace one, fixing the proportionality factor. In every dimension the unique optimum for $U$ is thus $S=\operatorname{diag}s$.

## A bounded test and the two incompatible characteristic functions

The fixed-point equations imply $s_i=z_i^2(Ps)_i\ge (Ps)_i/16$. In even dimension $d\ge4$,
```math
P^2=\mathbf1\mathbf1^T/d+2(I-F)/d^2 ,
\qquad
\min_{ij} (P^2)_{ij}\ge 1/(2d).
```
Consequently every $s_i\ge1/(512d)$. In the real ensemble, $s_i\ge1/[16(d+1)]$ follows after a single step. For $d\ge2$ take $b=e_2$ in the real ensemble and $b=Jv$ in the complex construction. Set $R_d=b^T/\sqrt{d\,b^TSb}$ and $R_1=0$. These rows are uniformly bounded and annihilate $v$. For every $d\ge2$ the normalized predicted covariance is exactly
```math
dR_d\bigl(S-(1-\theta^{-2})vv^T\bigr)R_d^T=1 .
```

For completeness, the required leading unit eigenvector can be measurably oriented with positive overlap. For the underlying Hermitian matrix $H$ (or the real ensemble), $e_1$ is cyclic almost surely. The squared absolute determinant of its Krylov matrix is a nonzero real polynomial in the independent coordinates. At the tridiagonal path adjacency matrix the determinant is one, because the $j$th column has entry one in row $j$ and zeros below it. The Gaussian has a density on the full Hermitian or symmetric space. Cyclicity implies the top eigenspace has nonzero projection of $e_1$, which persists under realification. Testing $W+\theta vv^T$ on the normalized projection of $v$ onto the top eigenspace of $W$ gives $\lambda=\lambda_{\max}(W+\theta vv^T)>\lambda_{\max}(W)$. On this event the normalized vector $(\lambda I-W)^{-1}v$ is the desired leading eigenvector, with positive overlap. This formula is continuous there and a measurable unit-vector fallback on the null complement suffices.

Along all even dimensions $d\ge4$, the preceding phase identity gives $R_d w=0$ almost surely. At argument one the characteristic function of the centered, scaled eigenvector coordinate is exactly one. The predicted standard Gaussian has characteristic function $e^{-1/2}$ there. This contradicts the optimizer-based conclusion of Conjecture 1.19.

The companion Lean code verifies the phase identity, its centered characteristic-function implication, the block semidefinite inequality and its equality case, and the two-step variance bound. A single Lean theorem constructing the Gaussian examples and verifying every hypothesis of the conjecture is still in progress.
