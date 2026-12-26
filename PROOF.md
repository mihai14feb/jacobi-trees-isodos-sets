# IsoDOS sets of periodic Jacobi matrices on trees

27 December 2026. Verified in Lean 4, not refereed.

## 1. The result

Let $`G`$ be a finite connected graph with vertex set $`V`$ and edge set $`E`$. Loops, parallel edges and leaves are allowed. Put $`p=|V|`$, $`q=|E|`$ and $`r=q-p+1`$, the number of independent cycles. A *parameter* is a pair $`\theta=(b,a)`$ with a potential $`b\in\mathbb R^V`$ and weights $`a\in(0,\infty)^E`$. We lift $`b`$ and $`a`$ to the universal cover of $`G`$, which is a tree. This gives the periodic Jacobi operator

```math
(H_\theta\psi)(x)=b_x\,\psi(x)+\sum_{e=xy}a_e\,\psi(y)
```

on the square summable functions on the tree. Its *density of states* $`dk_\theta`$ is the average over $`v\in V`$ of the spectral measures of $`H_\theta`$ at a lift of $`v`$. The *IsoDOS set* of $`\theta`$ is

```math
\mathcal I(\theta)=\{\theta'\in\mathbb R^V\times(0,\infty)^E:\ dk_{\theta'}=dk_\theta\}.
```

N. Avni, J. Breuer and B. Simon, [arXiv 1911.02612](https://arxiv.org/abs/1911.02612), introduced this notion. Problem 10.8 of their paper asks: Is the IsoDOS set a manifold? Is it perhaps a torus? If $`G`$ is a cycle, the operator is a periodic Jacobi matrix on the integers, and for generic parameters the answer is the classical isospectral torus of dimension $`p-1`$.

*Generic* means: outside the zero set of a nonzero polynomial in $`(b,a)`$. This is an open and dense set.

> **Theorem 1.** Let $`r\ge 2`$. For generic $`\theta`$ the set $`\mathcal I(\theta)`$ is finite. More generally, for generic $`\theta`$ there are only finitely many pairs of a graph $`G'`$ with vertex set $`V`$ and edge set $`E`$ and a parameter on $`G'`$ with the density of states $`dk_\theta`$.
>
> Lean: `finite_isoDos`, `finite_isoDos_all`.

> **Theorem 2.** Let $`r\le 1`$. For generic $`\theta`$ with positive weights the set $`\mathcal I(\theta)`$ is, near $`\theta`$, a smooth submanifold. Its dimension is $`p-1`$ if $`G`$ is a tree, and $`\ell-1`$ if $`G`$ has exactly one cycle and this cycle has length $`\ell`$.
>
> Lean: `tree_dimension`, `cycle_dimension`.

So for generic parameters the IsoDOS set is a manifold near $`\theta`$ in all cases. But for $`r\ge2`$ it has dimension zero. It is not a torus of positive dimension, and every continuous flow on it is constant. Section 7 also describes the whole set $`\mathcal I(\theta)`$ for $`r\le1`$ and every $`\theta`$, by two characteristic polynomials.

The word generic cannot be dropped, and finite does not mean that $`\theta`$ is the only point. Both can be seen on theta graphs. Let $`G`$ have two vertices $`u,v`$, the *hubs*, that are joined by $`k`$ paths, the *arms*. The arm $`i`$ has $`n_i\ge0`$ interior vertices. Let $`A_i`$ be the characteristic polynomial of the Jacobi matrix of the interior of the arm $`i`$, let $`c_i`$ be the product of the weights along the arm $`i`$, and let $`N_u`$ and $`N_v`$ be the characteristic polynomials of the Jacobi matrices of $`G-v`$ and $`G-u`$. Put $`A=\prod_i A_i`$.

> **Theorem 3.** Let $`\theta`$ be a parameter on a theta graph.
>
> (a) Every parameter with the same $`A_i`$, the same $`c_i`$ and the same product $`N_uN_v`$ is in $`\mathcal I(\theta)`$.
>
> (b) Suppose that all zeros of $`A`$ are simple. Let $`L`$ and $`R`$ be monic polynomials of the same degree with $`LR=N_uN_v`$. There is a parameter with the same $`A_i`$, the same $`c_i`$ and with $`N_u=L`$, $`N_v=R`$ if and only if $`L(\lambda)A'(\lambda)\lt0`$ at every zero $`\lambda`$ of $`A`$.
>
> (c) Let $`k\ge2`$, let all arms have one interior vertex, and let the potentials at these $`k`$ vertices be equal. Let $`\alpha_i`$ and $`\beta_i`$ be the squares of the weights on the arm $`i`$ at $`u`$ and at $`v`$. If $`(\alpha_i)`$ and $`(\beta_i)`$ are not proportional, then $`\mathcal I(\theta)`$ contains an embedded sphere of dimension $`k-2`$ through $`\theta`$.
>
> Lean: `theta_partners`, `theta_regroup_iff`, `sphere_isoDos`.

By (a) and (b), the zeros of $`N_uN_v`$ can be split into two halves in several ways, and each splitting with the right signs gives a point of $`\mathcal I(\theta)`$. By (c), $`\mathcal I(\theta)`$ is infinite for some parameters on the complete bipartite graph $`K_{2,3}`$, which has $`r=2`$ and no leaves.

*Remarks on the setting.* Avni, Breuer and Simon consider graphs without leaves. Then $`r=1`$ means that $`G`$ is a cycle, $`\ell=p`$, and Theorem 2 gives the dimension of the classical torus. One can also fix the tree and the period $`p`$ and let the graph vary. Two finite graphs with the same universal cover have a common finite cover, by a theorem of F. T. Leighton (J. Combin. Theory Ser. B 33 (1982), 231–238), so they have the same quotient $`q/p`$. Hence Theorem 1 also covers this version of the question.

## 2. The equations of the Green functions

Write $`X=1/z`$ and $`w_e=a_e^2`$. For a vertex $`v`$ with a lift $`\tilde v`$ and for an edge $`e=ij`$ with a lift $`\tilde\imath\tilde\jmath`$ put

```math
g_v=\sum_{k\ge0}\langle\delta_{\tilde v},H_\theta^k\delta_{\tilde v}\rangle X^{k+1},\qquad f_e=a_e\sum_{k\ge0}\langle\delta_{\tilde\imath},H_\theta^k\delta_{\tilde\jmath}\rangle X^{k+1}.
```

These are the diagonal Green function and $`a_e`$ times the Green function between two neighbors, as power series in $`X`$. A closed walk on a tree crosses every edge the same number of times in both directions. So the coefficients are polynomials in $`b`$ and $`w`$. Let $`F_v`$ be the sum of $`f_e`$ over the edges at $`v`$, where a loop counts twice.

> **Lemma 1.** For all vertices $`v`$ and all edges $`e=ij`$
>
> ```math
> g_v\,(1-Xb_v)=X\,(1+F_v),\qquad\qquad (1)
> ```
>
> ```math
> f_e\,(1+f_e)=w_e\,g_i\,g_j.\qquad\qquad (2)
> ```
>
> Lean: `exists_solution`.

*Proof.* Equation (1) is the equation $`(z-H)G=1`$ on the diagonal. Remove the lift of $`e`$ from the tree, and let $`m`$ be the diagonal Green function at $`\tilde\jmath`$ of the component that contains $`\tilde\jmath`$. The standard formulas for the removal of an edge are $`f_e=w_eg_im`$ and $`g_j=m\,(1+f_e)`$. Together they give (2). ∎

The equations have only one solution with $`g_v(0)=0`$ and $`f_e(0)=0`$: by (1) and by $`f_e=w_eg_ig_j-f_e^2`$, the coefficients of $`X^{n+1}`$ are determined by the coefficients up to $`X^n`$.

The measure $`dk_\theta`$ has compact support. So it is determined by its moments, and these are $`\mu_k/p`$ with

```math
\mu_k=\sum_{v}\langle\delta_{\tilde v},H_\theta^k\delta_{\tilde v}\rangle\in\mathbb R[b,w],\qquad \sum_v g_v=\sum_{k\ge0}\mu_kX^{k+1}.
```

> **Lemma 2.** Let $`K`$ be a field of characteristic zero, let $`b\in K^V`$ and $`w\in(K\setminus\{0\})^E`$, and let $`g,f`$ be the solution of (1) and (2) over $`K`$. Let $`D`$ be a derivation of $`K`$, applied to power series coefficient by coefficient, and let $`\partial=X^2\,d/dX`$. Then
>
> ```math
> \sum_vD g_v=\partial\Bigl(\sum_vD(b_v)\,g_v+\sum_e\frac{D(w_e)}{w_e}\,f_e\Bigr).
> ```
>
> Lean: `relation`, which contains this lemma and Step 1 of Proposition 7.

*Proof.* Let $`\delta_1,\delta_2`$ be two derivations of the field of Laurent series. By (1), $`1/X-b_v=(1+F_v)/g_v`$. By (2), $`\delta f_e\bigl(\tfrac1{f_e}+\tfrac1{1+f_e}\bigr)=\tfrac{\delta w_e}{w_e}+\tfrac{\delta g_i}{g_i}+\tfrac{\delta g_j}{g_j}`$ for every derivation $`\delta`$. Hence

```math
\sum_v\delta_1\bigl(\tfrac1X-b_v\bigr)\,\delta_2g_v=\sum_e\delta_1f_e\Bigl(\frac{\delta_2g_i}{g_i}+\frac{\delta_2g_j}{g_j}\Bigr)-\sum_v\frac{1+F_v}{g_v^2}\,\delta_1g_v\,\delta_2g_v ,
```

and so the expression

```math
\sum_v\delta_1\bigl(\tfrac1X-b_v\bigr)\,\delta_2g_v+\sum_e\delta_1f_e\,\frac{\delta_2w_e}{w_e}
```

is symmetric in $`\delta_1`$ and $`\delta_2`$. Take $`\delta_1=\partial`$ and $`\delta_2=D`$. Since $`\partial(1/X)=-1`$, $`\partial b=\partial w=0`$ and $`D(1/X)=0`$, the symmetry says $`-\sum_vDg_v+\sum_e\partial f_e\,D(w_e)/w_e=-\sum_vD(b_v)\,\partial g_v`$. ∎

## 3. Signs and contractions

Let $`H(b,a)`$ be the finite symmetric matrix on $`\mathbb R^V`$ with diagonal $`b`$ to which every edge $`e=ij`$ adds $`a_e(E_{ij}+E_{ji})`$. So a loop adds $`2a_e`$ to the diagonal. For signs $`s\in\{\pm1\}^E`$ let $`sa`$ be the weights $`s_ea_e`$. In this section the weights are arbitrary real numbers. Let $`K(G;b,a)`$ be the space of all $`(\beta,\alpha)\in\mathbb R^V\times\mathbb R^E`$ with

```math
\operatorname{tr}\bigl(H(b,sa)^k\,H(\beta,s\alpha)\bigr)=0\quad\text{for all signs } s \text{ and all } k\ge0.\qquad\qquad (3)
```

These are the directions in which the traces of all powers of all matrices $`H(b,sa)`$ have derivative zero.

> **Lemma 3.** If $`\dim K(G;b,a)\le d`$ at one point $`(b,a)`$, then this holds for generic $`(b,a)`$.
>
> Lean: `kerS_generic`.

*Proof.* The conditions (3) are linear in $`(\beta,\alpha)`$ with coefficients that are polynomials in $`(b,a)`$. At the given point some minor of size $`p+q-d`$ is not zero. ∎

> **Lemma 4.** Let $`f`$ be an edge of the graph $`G'`$ that joins two different vertices $`x`$ and $`y`$. Let $`G=G'/f`$ be the contracted graph, in which $`f`$ is removed and $`y`$ is identified with $`x`$.
>
> (i) For every $`(b,a)`$ there is a point $`(b',a')`$ with $`\dim K(G';b',a')\le\dim K(G;b,a)+1`$.
>
> (ii) Suppose that $`G'`$ has a closed trail at $`x`$ that avoids $`y`$. If all $`b_v\ge0`$ and all $`a_e\gt0`$, then there is a point $`(b',a')`$ with $`\dim K(G';b',a')\le\dim K(G;b,a)`$.
>
> Lean: `finrank_kerS_contract`, `finrank_ker_L0_le_succ`, `finrank_ker_L0_le`.

A closed trail is a closed walk with at least one edge that uses no edge twice. A loop at $`x`$ is a closed trail.

*Proof.* *The point.* Fix $`c_1,c_2\gt0`$ with $`c_1^2+c_2^2=1`$ and a large number $`B`$. Let $`\psi=(c_1,c_2)`$ and $`n=(-c_2,c_1)`$ be the rotated basis of the plane of $`x`$ and $`y`$. Put $`k_x=c_1`$, $`k_y=c_2`$, $`\tau_x=-c_2/c_1`$, $`\tau_y=c_1/c_2`$, and $`k_v=1`$, $`\tau_v=0`$ for the other vertices. We choose $`b'_v=b_v`$ for $`v\ne x,y`$, $`a'_e=a_e/(k_ik_j)`$ for the edges $`e=ij\ne f`$, and $`b'_x,b'_y,a'_f`$ such that the potential at $`x,y`$ and the edge $`f`$ together give the block $`b_x\psi\psi^T+Bnn^T`$. For a vertex $`v`$ of $`G'`$ let $`\hat e_v`$ be the basis vector of its image in $`G`$, where $`\psi`$ plays the role of the vector of the vertex $`x`$ of $`G`$. Then $`e_v/k_v=\hat e_v+\tau_vn`$ for every vertex $`v`$. So in the rotated basis, with $`n`$ first, the matrix of $`G'`$ is

```math
H'=\begin{pmatrix}B+\nu&h^T\\h&H\end{pmatrix},\qquad H=H(b,a),\quad \nu=\nu[a],\quad h=h[a],
```

where for $`\alpha\in\mathbb R^E`$ we write $`\nu[\alpha]=\sum_{e=ij}2\alpha_e\tau_i\tau_j`$ and $`h[\alpha]=\sum_{e=ij}\alpha_e(\tau_j\hat e_i+\tau_i\hat e_j)`$. Signs $`s_e`$ for the edges $`e\ne f`$ just replace $`a`$ by $`sa`$. We only use signs with $`s_f=1`$.

*The directions.* If $`B\ne b_x`$, every direction $`(\beta',\alpha')`$ on $`G'`$ has unique coordinates $`(\beta,\alpha,\omega,\eta)`$ with $`(\beta,\alpha)\in\mathbb R^V\times\mathbb R^E`$ and $`\omega,\eta\in\mathbb R`$: the direction of the block of $`x,y`$ is $`\beta_x\psi\psi^T+\eta nn^T+\omega(b_x-B)(\psi n^T+n\psi^T)`$, and $`\beta'_v=\beta_v`$ for $`v\neq x,y`$, $`\alpha'_e=\bigl(\alpha_e-\omega a_e(\tau_i+\tau_j)\bigr)/(k_ik_j)`$ for $`e\neq f`$. Here $`\omega`$ is the speed of the rotation of $`\psi`$ and $`n`$.

*The identity.* Put $`R=(z-H)^{-1}`$ and $`Q=z-B-\nu-h^TRh`$. Let $`X_x`$ be the sum of $`a_e\hat e_j`$ over the ends of edges $`e\ne f`$ at $`x`$, where $`j`$ is the other end of $`e`$, and let $`X_y`$ be the same for $`y`$. Then $`h=\tau_xX_x+\tau_yX_y`$. Put $`m=(1+\tau_x^2)X_x+(1+\tau_y^2)X_y`$ and

```math
W=-\nu[a\sigma]-2h_x-2m^TRh,\qquad \sigma_e=\tau_i+\tau_j\ \text{ for } e=ij.
```

Let $`\Delta'`$ be the matrix $`H(\beta',\alpha')`$ of the direction with the coordinates $`(\beta,\alpha,\omega,\eta)`$, in the rotated basis, and let $`\Delta=H(\beta,\alpha)`$. Then

```math
Q\operatorname{tr}\bigl((z-H')^{-1}\Delta'\bigr)=\eta+\omega W+Q\operatorname{tr}(R\Delta)+\nu[\alpha]+2h^TRh[\alpha]+h^TR\Delta Rh.\qquad\qquad (4)
```

To see this, write the inverse of $`z-H'`$ with the Schur complement $`Q`$. For $`\omega=0`$ this gives (4). Put $`\rho=Rh`$, and let $`\rho_i`$ be the coordinate of $`\rho`$ at the image of $`i`$. The coefficient of $`\omega`$ is

```math
-\nu[a\sigma]-2\rho^Th[a\sigma]+2(b_x-B)\rho_x-Q\operatorname{tr}\bigl(R\,H(0,a\sigma)\bigr)-\rho^TH(0,a\sigma)\rho .
```

If $`\tau_i\ne0`$, then the image of $`i`$ is $`x`$. This gives

```math
\operatorname{tr}\bigl(RH(0,a\sigma)\bigr)=2\rho_x,\qquad \rho^TH(0,a\sigma)\rho=2\rho_x\,h^T\rho,\qquad \nu\rho_x-\rho^Th[a\sigma]=-\sum_{e=ij}a_e(\tau_j^2\rho_i+\tau_i^2\rho_j).
```

So the terms with $`B`$ and with $`h^T\rho`$ cancel, and the coefficient of $`\omega`$ is $`-\nu[a\sigma]-2(z-b_x)\rho_x-2\sum_{e=ij} a_e(\tau_j^2\rho_i+\tau_i^2\rho_j)`$. The row $`x`$ of $`(z-H)\rho=h`$ is $`(z-b_x)\rho_x=h_x+(X_x+X_y)^T\rho`$, and the last sum is $`(\tau_x^2X_x+\tau_y^2X_y)^T\rho`$. Together this is $`W`$.

*The limit.* Suppose that $`(\beta',\alpha')\in K(G';b',a')`$. Then the left side of (4) is zero for all signs $`s`$ on $`E`$, as a power series in $`X=1/z`$. Write $`(\beta,\alpha)=B^{-1}(\tilde\beta,\tilde\alpha)`$. The right side of (4) becomes $`L_0+B^{-1}L_1`$ with two linear maps $`L_0,L_1`$ of $`(\tilde\beta,\tilde\alpha,\omega,\eta)`$ that do not depend on $`B`$, and

```math
L_0=\eta+\omega W_s-\operatorname{tr}\bigl(R_s\,H(\tilde\beta,s\tilde\alpha)\bigr),
```

where the index $`s`$ means that $`a`$ is replaced by $`sa`$. For large $`B`$ the kernel of $`L_0+B^{-1}L_1`$ is not larger than the kernel of $`L_0`$. So $`\dim K(G';b',a')\le\dim\ker L_0`$ for large $`B`$. On $`\ker L_0`$ with $`\omega=0`$ the constant coefficient in $`X`$ gives $`\eta=0`$, and then $`(\tilde\beta,\tilde\alpha)\in K(G;b,a)`$. This proves (i).

*The closed trail.* For (ii) we show that $`\omega=0`$ on $`\ker L_0`$. Let $`e_1,\dots,e_l`$ be the edges of a closed trail at $`x`$ that avoids $`y`$. For a function of the signs, let the *trail coefficient* be the coefficient of the monomial $`s_{e_1}\cdots s_{e_l}`$, after all squares $`s_e^2`$ are replaced by $`1`$. Look at the coefficient of $`X^{l-1}`$ in $`L_0=0`$. The term $`\eta`$ does not depend on $`s`$. In the trace the coefficient of $`X^{l-1}`$ is zero for $`l=1`$ and $`\operatorname{tr}\bigl(H(b,sa)^{l-2}H(\tilde\beta,s\tilde\alpha)\bigr)`$ for $`l\ge2`$. It has degree at most $`l-1`$ in $`s`$. So in both terms the trail coefficient is zero. For $`l\ge2`$ the coefficient of $`X^{l-1}`$ in $`W_s`$ is

```math
-2\,\bigl((1+\tau_x^2)X_x+(1+\tau_y^2)X_y\bigr)^T H(b,sa)^{l-2}\,\bigl(\tau_xX_x+\tau_yX_y\bigr).
```

It has degree at most $`l`$ in $`s`$, so only products in which every edge of the trail occurs exactly once contribute to the trail coefficient. No edge of the trail ends at $`y`$, so the terms with $`X_y`$ do not contribute. The remaining term is $`-2(1+\tau_x^2)\tau_x\,X_x^TH(b,sa)^{l-2}X_x`$. Since $`b\ge0`$ and $`a\gt0`$, all products in it have coefficients $`\ge0`$, and the trail itself gives a positive one. So the trail coefficient of $`W_s`$ is not zero. For $`l=1`$ the trail is a loop $`e`$ at $`x`$, the constant coefficient of $`W_s`$ is $`-\nu[sa\sigma]-2h_x`$, and the coefficient of $`s_e`$ in it is $`-4a_e\tau_x^3-4a_e\tau_x\ne0`$. In both cases $`\omega=0`$. ∎

> **Lemma 5.** Let $`G`$ be connected with $`q\ge p+1`$ and $`p\ge2`$, and suppose that $`G`$ has a loop or $`p\ge3`$. Then some edge joins two different vertices $`x`$ and $`y`$ such that there is a closed trail at $`x`$ that avoids $`y`$.
>
> Lean: `exists_contractible`.

*Proof.* If there is a loop at $`x`$, take any edge from $`x`$ to another vertex. Now let $`G`$ have no loops and $`p\ge3`$. Some vertex $`y_0`$ has degree at most $`q-p+1`$. Otherwise $`2q\ge p(q-p+2)`$, that is, $`(p-2)q\le(p-2)p`$, which contradicts $`q\ge p+1`$. So $`G-y_0`$ has $`p-1`$ vertices and at least $`p-1`$ edges, and it contains a cycle $`C`$. Since $`G`$ is connected and $`C`$ avoids $`y_0`$, some edge joins a vertex $`x`$ of $`C`$ to a vertex $`y`$ outside $`C`$. ∎

> **Proposition 6.** For generic $`(b,a)`$ the dimension of $`K(G;b,a)`$ is at most $`p-1`$ if $`r=0`$, at most $`\ell-1`$ if $`r=1`$ and $`\ell`$ is the length of the cycle, and it is $`0`$ if $`r\ge2`$.
>
> Lean: `finrank_tree_aux`, `finrank_cycle_aux`, `exists_inj`.

*Proof.* By Lemma 3 one point is enough, and this point can always be moved to one with positive $`b`$ and $`a`$. We use induction on $`p`$. If $`p=1`$, then (3) with $`k=0`$ says $`\beta+2\sum_es_e\alpha_e=0`$ for all signs, so $`K=0`$. A contraction does not change $`r`$ and keeps the graph connected.

Let $`r=0`$ and $`p\ge2`$. Contract any edge and use Lemma 4 (i). There are $`p-1`$ steps.

Let $`r=1`$ and $`p\ge2`$. If $`\ell\ge2`$, contract an edge of the cycle and use Lemma 4 (i); the length of the cycle drops by one. If $`\ell=1`$, the cycle is a loop at a vertex $`x`$. Contract an edge from $`x`$ to another vertex and use Lemma 4 (ii); the length stays the same.

Let $`r\ge2`$ and $`p\ge2`$. If $`G`$ has a loop or $`p\ge3`$, use Lemma 5 and Lemma 4 (ii). It remains the graph with two vertices and $`q\ge3`$ parallel edges. Take $`b_1\ne b_2`$ and all $`a_e=1`$. For $`k=0`$ condition (3) is $`\beta_1+\beta_2=0`$. For $`k=1`$ it is $`b_1\beta_1+b_2\beta_2+2\bigl(\sum_es_e\bigr)\bigl(\sum_es_e\alpha_e\bigr)=0`$. The coefficient of $`s_es_{e'}`$ is $`2(\alpha_e+\alpha_{e'})`$. So $`\alpha_e=-\alpha_{e'}`$ for all pairs of different edges, and since there are at least three edges, $`\alpha=0`$. Then $`(b_1-b_2)\beta_1=0`$, so $`\beta=0`$. ∎

## 4. No derivation kills all moments

Let $`K_0=\mathbb R(b,w)`$ be the field of rational functions in the $`p+q`$ variables $`b_v,w_e`$. The moments $`\mu_k`$ are elements of $`\mathbb R[b,w]`$.

> **Proposition 7.** Let $`r\ge2`$. If a derivation $`D`$ of $`K_0`$ over $`\mathbb R`$ satisfies $`D\mu_k=0`$ for all $`k`$, then $`D=0`$.
>
> Lean: `derivation_eq_zero`.

*Proof.* Suppose that $`D\ne0`$.

*Step 1. A linear relation.* By Lemma 2 the power series $`\sum_vD(b_v)g_v+\sum_e(D(w_e)/w_e)f_e`$ is killed by $`\partial`$. Its constant coefficient is zero, so it is zero. After multiplication by a common denominator we get polynomials $`B_v,\Gamma_e\in\mathbb R[b,w]`$, not all zero, with

```math
\sum_vB_v(b,w)\,g_v+\sum_e\Gamma_e(b,w)\,f_e=0.\qquad\qquad (5)
```

*Step 2. The relation at all points.* Consider the $`p+q+1`$ elements $`1/X`$, $`g_v`$, $`f_e`$ of the field of Laurent series over $`K_0`$. By (1) and (2),

```math
b_v=\frac1X-\frac{1+F_v}{g_v},\qquad w_e=\frac{f_e(1+f_e)}{g_ig_j}.\qquad\qquad (6)
```

So these elements generate a field that contains the $`p+q+1`$ algebraically independent elements $`1/X`$, $`b_v`$, $`w_e`$. Hence they are algebraically independent over $`\mathbb R`$. Insert (6) into (5). This gives a rational identity between independent elements. So (5) holds for all real numbers $`z`$, $`g_v\ne0`$, $`f_e`$ if $`b`$ and $`w`$ are defined by (6) with $`z`$ in place of $`1/X`$.

*Step 3. Eigenvectors.* Let $`z`$ be real, let $`u\in\mathbb R^V`$ have no zero entry, and let $`a\in\mathbb R^E`$. For small $`t\ne0`$ use $`g_v=u_v^2/t`$ and $`f_e=a_eu_iu_j/t`$ in Step 2. By (6), for $`t\to0`$ the number $`w_e`$ tends to $`a_e^2`$, and $`b_v`$ tends to the value for which $`H(b,a)u=zu`$. Multiply (5) by $`t`$ and let $`t\to0`$. The result is

```math
u^T\Delta(b,a)\,u=0\quad\text{whenever } H(b,a)u=zu \text{ and } u \text{ has no zero entry},\qquad\qquad (7)
```

where $`\Delta(b,a)=H(\beta,\alpha)`$ with $`\beta_v=B_v(b,a^2)`$ and $`\alpha_e=\tfrac12a_e\Gamma_e(b,a^2)`$.

*Step 4. Traces.* Put $`T(z;b,a)=\operatorname{tr}\bigl(\operatorname{adj}(z-H(b,a))\,\Delta(b,a)\bigr)`$. This is a polynomial in $`z,b,a`$ of degree less than $`p`$ in $`z`$. We claim that $`T=0`$. First let $`H(b,a)u=zu`$ with all $`u_v\gt0`$ and all $`a_e\gt0`$. The quadratic form of $`z-H(b,a)`$ is $`y\mapsto\sum_{e=ij}a_eu_iu_j(y_i/u_i-y_j/u_j)^2`$, so its kernel is spanned by $`u`$, since $`G`$ is connected. Hence the adjugate is a multiple of $`uu^T`$, and $`T(z;b,a)=0`$ by (7).

Suppose that $`T\ne0`$. For a variable $`\varepsilon`$ write $`T(z;b,\varepsilon\rho)=\varepsilon^mT_0(z;b,\rho)+\varepsilon^{m+1}(\cdots)`$ with a polynomial $`T_0\ne0`$. Fix a vertex $`i`$, numbers $`\rho_e\gt0`$ and a potential $`b`$ with $`b_j\lt b_i`$ for all $`j\ne i`$. Let $`d_j`$ be the distance from $`j`$ to $`i`$. Define $`y_i=1`$ and, by recursion on the distance,

```math
y_j=\frac1{b_i-b_j}\sum_{e=jj',\ d_{j'}=d_j-1}\rho_e\,y_{j'}\gt0\qquad(j\ne i).
```

For $`\varepsilon\gt0`$ take $`z=b_i`$, $`u_j=\varepsilon^{d_j}y_j`$ and $`a=\varepsilon\rho`$, and let $`b(\varepsilon)`$ be the potential with $`H(b(\varepsilon),a)u=zu`$. Its entry at $`j`$ is $`z-\sum_{e=jj'}\varepsilon^{1+d_{j'}-d_j}\rho_ey_{j'}/y_j`$. So $`b(\varepsilon)\to b`$ for $`\varepsilon\to0`$. Since $`T(b_i;b(\varepsilon),\varepsilon\rho)=0`$, division by $`\varepsilon^m`$ and $`\varepsilon\to0`$ give $`T_0(b_i;b,\rho)=0`$. This holds on an open set of $`(b,\rho)`$, so the polynomial $`T_0(b_i;b,\rho)`$ is zero, for every vertex $`i`$. So $`T_0`$, as a polynomial in $`z`$ of degree less than $`p`$, has the $`p`$ different zeros $`b_i`$. Hence $`T_0=0`$, a contradiction.

*Step 5. The end.* Since $`T=0`$, the expansion of $`(z-H)^{-1}`$ in powers of $`1/z`$ gives $`\operatorname{tr}\bigl(H(b,a)^k\Delta(b,a)\bigr)=0`$ for all $`k`$ and all real $`b,a`$. Replace $`a`$ by $`sa`$ with signs $`s`$. The polynomials $`B_v,\Gamma_e`$ only depend on $`a^2`$, so $`\Delta(b,sa)=H(\beta,s\alpha)`$ with the same $`\beta,\alpha`$. Hence $`(\beta,\alpha)\in K(G;b,a)`$ for all $`(b,a)`$. By Proposition 6 this space is zero for generic $`(b,a)`$. So all $`B_v`$ and $`\Gamma_e`$ are zero, a contradiction. ∎

## 5. Proof of Theorem 1

Let $`r\ge2`$, let $`n=p+q`$, and let $`L\subseteq K_0`$ be the field that is generated by all moments $`\mu_k`$. By Proposition 7 every derivation of $`K_0`$ over $`L`$ is zero. A finitely generated field extension of characteristic zero without nonzero derivations is algebraic. So $`K_0`$ is algebraic over $`L`$, and there are $`n`$ moments $`\mu_{k_1},\dots,\mu_{k_n}`$ that are algebraically independent over $`\mathbb R`$.

> **Proposition 8.** Let $`r\ge2`$, and let $`G'`$ be a finite graph with $`p'`$ vertices and $`q'`$ edges, connected or not, and let $`p'+q'\le p+q`$. For generic $`\theta`$ on $`G`$ there are only finitely many parameters $`\theta'`$ on $`G'`$ with $`dk_{\theta'}=dk_\theta`$.
>
> Lean: `finite_isoDos_other`.

*Proof.* Let $`\mu'_k\in\mathbb R[b',w']`$ be the moments of $`G'`$, multiplied by $`p/p'`$. If $`dk_{\theta'}=dk_\theta`$, then $`\mu'_k(\theta')=\mu_k(\theta)`$ for all $`k`$, and so $`S(\mu'_{k_1},\dots,\mu'_{k_n})(\theta')=S(\mu_{k_1},\dots,\mu_{k_n})(\theta)`$ for every polynomial $`S`$ in $`n`$ variables.

If $`\mu'_{k_1},\dots,\mu'_{k_n}`$ are algebraically dependent, take $`S\ne0`$ with $`S(\mu'_{k_1},\dots,\mu'_{k_n})=0`$. The polynomial $`P=S(\mu_{k_1},\dots,\mu_{k_n})`$ is not zero, and for $`P(\theta)\ne0`$ there is no $`\theta'`$ at all.

If they are independent, then $`n\le p'+q'`$, so equality holds and every variable $`x`$ among the $`b'_v,w'_e`$ is a zero of a nonzero polynomial with coefficients in $`\mathbb R[\mu'_{k_1},\dots,\mu'_{k_n}]`$. Let $`S_x(\mu'_{k_1},\dots,\mu'_{k_n})`$ be its leading coefficient and let $`S=\prod_xS_x\ne0`$. Again $`P=S(\mu_{k_1},\dots,\mu_{k_n})\ne0`$. Let $`P(\theta)\ne0`$. The values of all these coefficients at $`\theta'`$ only depend on $`\theta`$, and the leading coefficients are not zero. So every coordinate of $`(b',w')`$ is one of finitely many numbers. Since the weights are positive, $`w'`$ determines $`a'`$.

Here $`P`$ is a nonzero polynomial in $`b`$ and $`w=a^2`$, so it is also a nonzero polynomial in $`b`$ and $`a`$. ∎

There are finitely many graphs with vertex set $`V`$ and edge set $`E`$. Apply Proposition 8 to each of them and multiply the polynomials. This proves Theorem 1. In particular, the finite nonempty set $`\mathcal I(\theta)`$ is not homeomorphic to a torus of positive dimension (Lean: `generic_not_torus`).

## 6. Two tools

From now on we use the normalization $`g_v=Xu_v`$, so $`u_v(0)=1`$, and

```math
u_v\,(1-Xb_v)=1+F_v,\qquad f_e\,(1+f_e)=X^2w_e\,u_iu_j.\qquad\qquad (8)
```

> **Lemma 9.** Put $`M=\prod_e(1+f_e)\big/\prod_vu_v`$. Then $`\sum_vu_v=p-X\,M'/M`$. So the moments and the power series $`M`$ determine each other.
>
> Lean: `trace_formula`.

*Proof.* Let $`\delta=X\,d/dX`$. The first equation of (8) gives $`(\delta u_v/u_v)(1+F_v)+(1+F_v)-u_v=\delta F_v`$. The second one gives $`f_e(\delta u_i/u_i+\delta u_j/u_j)=\delta f_e\bigl(1+\tfrac{f_e}{1+f_e}\bigr)-2f_e`$. Sum the first equation over $`v`$ and use the second one:

```math
\sum_v\frac{\delta u_v}{u_v}+\sum_e\delta f_e\Bigl(1+\frac{f_e}{1+f_e}\Bigr)+p-\sum_vu_v=2\sum_e\delta f_e .
```

Since $`\tfrac{f}{1+f}=1-\tfrac1{1+f}`$, this is $`\sum_vu_v=p+\sum_v\delta u_v/u_v-\sum_e\delta f_e/(1+f_e)=p-\delta M/M`$. The constant coefficient of $`M`$ is $`1`$. ∎

> **Lemma 10.** Let $`d,u_0,u,u_1,A_0,A_1`$ be power series, let $`d`$ be invertible, and let $`x,y`$ be power series with $`x(0)=y(0)=0`$ and
>
> ```math
> ud=1+x+y,\qquad x(1+x)=A_0u_0u,\qquad y(1+y)=A_1uu_1 .
> ```
>
> Then $`h=x-\dfrac{A_0}{d}u_0=y-\dfrac{A_1}{d}u_1`$, and $`h(1+h)=\dfrac{A_0A_1}{d^2}u_0u_1`$, and $`(1+x)(1+y)=(1+h)\,ud`$.
>
> Lean: `integrate_out`.

*Proof.* Put $`\xi=A_0u_0/d`$ and $`\zeta=A_1u_1/d`$. Then $`x(1+x)=\xi(1+x+y)`$ and $`y(1+y)=\zeta(1+x+y)`$. The difference of the two equations is $`(x-y)(1+x+y)=(\xi-\zeta)(1+x+y)`$, so $`x-\xi=y-\zeta=h`$. The first equation is $`h(1+x)=\xi y`$. With $`x=h+\xi`$ and $`y=h+\zeta`$ it becomes $`h(1+h)=\xi\zeta`$. With $`\xi=x-h`$ it becomes $`h(1+x+y)=xy`$, and this gives $`(1+x)(1+y)=(1+h)(1+x+y)`$. ∎

So a vertex of degree two can be removed as in a Schur complement: the two edges are replaced by one edge with the solution $`h`$, and the diagonal terms at the two neighbors change by $`-A_0/d`$ and $`-A_1/d`$.

## 7. At most one cycle

Let $`H=H(b,a)`$. If $`G`$ has exactly one cycle, fix an edge $`e_0=xy`$ of the cycle, and let $`H^-`$ be the matrix $`H(b,sa)`$ in which only the sign of $`e_0`$ is changed.

> **Proposition 11.** Let $`\theta`$ be a parameter on $`G`$.
>
> (i) Let $`G`$ be a tree. Then $`\mathcal I(\theta)`$ is the set of all $`\theta'`$ with positive weights for which $`H`$ has the same characteristic polynomial as for $`\theta`$.
>
> (ii) Let $`G`$ have exactly one cycle. Then $`\mathcal I(\theta)`$ is the set of all $`\theta'`$ with positive weights for which $`H`$ and $`H^-`$ have the same characteristic polynomials as for $`\theta`$.
>
> Lean: `mem_isoDos_tree`, `mem_isoDos_cycle`.

*Proof.* (i) A tree is its own universal cover. So $`\mu_k=\operatorname{tr}H^k`$.

(ii) First a remark on trees. Let $`N`$ be the matrix with diagonal entries $`d_v`$ and entries $`-Xa_e`$ for the edges $`e=ij`$ of a tree, where the $`d_v`$ are power series with constant coefficient $`1`$. If $`u,f`$ solve $`u_vd_v=1+F_v`$ and $`f_e(1+f_e)=X^2a_e^2u_iu_j`$, then

```math
u_v=(N^{-1})_{vv},\qquad \prod_e(1+f_e)=\det N\cdot\prod_vu_v.\qquad\qquad (9)
```

This is clear for one vertex. Let $`y`$ be a leaf with the edge $`e`$ and the neighbor $`x`$. Then $`u_yd_y=1+f_e`$, so $`f_e=X^2a_e^2u_x/d_y`$. Hence the other $`u_v`$ solve the equations of the tree without $`y`$ and with $`d_x-X^2a_e^2/d_y`$ in place of $`d_x`$. This is the Schur complement of $`d_y`$ in $`N`$, and (9) follows by induction.

Now let $`G`$ have one cycle, and let $`u,f`$ be the solution of (8). Put $`F=f_{e_0}`$ and $`P^\pm=\det(1-XH^\pm)`$ with $`H^+=H`$. Let $`N`$ be the matrix $`1-XH`$ without the edge $`e_0`$, minus $`(F/u_x)E_{xx}+(F/u_y)E_{yy}`$. Then the $`u_v`$ and the $`f_e`$ with $`e\ne e_0`$ solve the equations of the tree $`G-e_0`$ with the diagonal of $`N`$. Put $`D=\det N`$ and $`\kappa=(N^{-1})_{xy}`$. By (9), $`(N^{-1})_{vv}=u_v`$ and $`M=D(1+F)`$. The matrices $`1-XH^\pm`$ differ from $`N`$ only in the rows and columns $`x,y`$. With $`X^2a_{e_0}^2u_xu_y=F(1+F)`$ the determinant of a $`2\times2`$ matrix gives

```math
P^\pm=D\Bigl(1+F+\frac{F\kappa^2}{u_xu_y}\mp2Xa_{e_0}\kappa\Bigr).
```

If $`e_0`$ is a loop, then $`x=y`$, $`\kappa=u_x`$, and the formula is also true. It follows that

```math
16M^2-8(P^++P^-)M+(P^+-P^-)^2=0.\qquad\qquad (10)
```

At $`X=0`$ this is $`16M^2-16M=0`$. So there is only one solution with $`M(0)=1`$, and $`P^+,P^-`$ determine $`M`$. By Lemma 9 they determine the moments.

Conversely, let $`\theta`$ and $`\theta'`$ have the same moments, so the same $`M`$, and let $`Q^\pm`$ be the polynomials for $`\theta'`$. Let $`\lambda`$ be the largest eigenvalue of $`H`$. By Perron and Frobenius it is simple, and $`\lambda-H^-`$ is positive definite, because the sign of $`e_0`$ cannot be removed by a change of signs at the vertices. So $`\det(z-H)\det(z-H^-)`$ changes its sign at $`z=\lambda`$. Suppose that $`P^++P^-\ne Q^++Q^-`$. The difference of the two equations (10) shows that $`M`$ is a rational function. So the discriminant $`256\,P^+P^-`$ of (10) is the square of a rational function, and it cannot be negative on an interval, a contradiction. Hence $`P^++P^-=Q^++Q^-`$ and $`(P^+-P^-)^2=(Q^+-Q^-)^2`$. So either $`P^\pm=Q^\pm`$ or $`P^\pm=Q^\mp`$. In the second case the largest eigenvalue of $`H`$ for $`\theta`$ is the largest eigenvalue of $`H^-`$ for $`\theta'`$, which is smaller than the largest eigenvalue of $`H`$ for $`\theta'`$. By symmetry the opposite is also true, a contradiction. ∎

*Proof of Theorem 2.* The characteristic polynomial of a matrix of size $`p`$ is determined by the traces of its powers with exponents $`1,\dots,p`$, and conversely. For a tree, $`\mathcal I(\theta)`$ is therefore given by the $`p`$ equations $`\operatorname{tr}H^k=\text{const}`$, $`1\le k\le p`$, for $`2p-1`$ variables. If $`G`$ has one cycle of length $`\ell`$, then $`\operatorname{tr}H^k=\operatorname{tr}(H^-)^k`$ for $`k\lt\ell`$, since a closed walk of length less than $`\ell`$ does not go around the cycle. So $`\mathcal I(\theta)`$ is given by the functions $`\operatorname{tr}H^k`$ with $`1\le k\le p`$ and $`\operatorname{tr}(H^-)^k`$ with $`\ell\le k\le p`$. These are $`2p-\ell+1`$ functions of $`2p`$ variables.

The derivative of $`\operatorname{tr}H(b,sa)^k`$ in the direction $`(\beta,\alpha)`$ is $`k\operatorname{tr}\bigl(H(b,sa)^{k-1}H(\beta,s\alpha)\bigr)`$. So the common kernel of the differentials of these functions is $`K(G;b,a)`$. Indeed, by the theorem of Cayley and Hamilton the conditions (3) with $`k\lt p`$ imply the others. The conditions for $`H^-`$ with $`k\lt\ell-1`$ agree with those for $`H`$, again because the closed walks are too short. And signs at the vertices change every $`s`$ into the trivial one or, if there is a cycle, into the one that only changes $`e_0`$. By Proposition 6 the dimension of the kernel is at most $`(2p-1)-p=p-1`$ for a tree and at most $`2p-(2p-\ell+1)=\ell-1`$ for one cycle, for generic $`\theta`$. So the differentials are linearly independent, and the implicit function theorem gives the claim. ∎

## 8. Theta graphs

*Proof of Theorem 3 (a).* Let the interior vertices of the arm $`i`$ be $`1,\dots,n_i`$, from $`u`$ to $`v`$, and let $`p_i=X^{n_i}A_i(1/X)`$. Write $`y_u`$ and $`y_v`$ for the values of the solution of (8) at the two hubs. Remove the interior vertices one after the other with Lemma 10. The result is a system for the two hubs with one power series $`h_i`$ for every arm. Schur complements of the path give the coefficients:

```math
y_u\,\frac{N_u^*}{\prod_ip_i}=1+\sum_ih_i=y_v\,\frac{N_v^*}{\prod_ip_i},\qquad h_i(1+h_i)\,p_i^2=X^{2n_i+2}c_i^2\,y_uy_v,\qquad\qquad (11)
```

where $`N_u^*`$ and $`N_v^*`$ are the polynomials $`N_u,N_v`$ in the variable $`X=1/z`$, multiplied by the power of $`X`$ that makes the constant coefficient $`1`$. For $`N_u`$ this is the expansion of the determinant at the hub $`u`$. Lemma 10 also gives

```math
M=\frac{\prod_i(1+h_i)\,p_i}{y_uy_v}.
```

Put $`\Pi=y_uy_v`$. By (11), $`\Pi\,N_u^*N_v^*=\bigl(1+\sum_ih_i\bigr)^2\prod_ip_i^2`$. This equation and the equations for $`h_i(1+h_i)`$ determine $`\Pi`$ and all $`h_i`$, coefficient by coefficient. They only contain the $`p_i`$, the $`c_i`$ and the product $`N_uN_v`$. So these data determine $`M`$, and by Lemma 9 the moments. ∎

*Paths.* For (b) we need the inverse problem for a path. Let $`b_1,\dots,b_n`$ be real, let $`w_1,\dots,w_n\gt0`$, and define $`P_0=1`$, $`P_1=z-b_1`$ and

```math
P_{j+1}=(z-b_{j+1})P_j-w_jP_{j-1}.
```

Then $`P_n`$ is the characteristic polynomial of the path with squared weights $`w_1,\dots,w_{n-1}`$, and $`P_{n-1}`$ belongs to the path without the last vertex.

> **Lemma 12.** Let $`P`$ be monic of degree $`n\ge1`$ with $`n`$ different real zeros, and let $`Q`$ be a polynomial of degree less than $`n`$. There are such $`b`$ and $`w`$ with $`P=P_n`$ and $`Q=w_nP_{n-1}`$ if and only if $`Q(\lambda)P'(\lambda)\gt0`$ at all zeros $`\lambda`$ of $`P`$. Conversely, $`P_n`$ always has $`n`$ different real zeros.
>
> Lean: `path_inverse`, `path_forward`.

*Proof.* Suppose that $`Q(\lambda)P'(\lambda)\gt0`$ at all zeros of $`P`$. Then $`Q/P=\sum_\lambda\varrho_\lambda/(z-\lambda)`$ with all $`\varrho_\lambda\gt0`$. For real $`\alpha\ge0`$ and $`\beta`$ consider $`g=\alpha z-\beta-Q/P`$. For nonreal $`z`$ the imaginary part of $`g(z)`$ is $`\operatorname{Im}z\,\bigl(\alpha+\sum_\lambda\varrho_\lambda|z-\lambda|^{-2}\bigr)\ne0`$, and on the real line $`g'\gt0`$. So the numerator $`S=(\alpha z-\beta)P-Q`$ has only real and simple zeros, and $`S'P\gt0`$ at these zeros.

With $`\alpha=1`$ and $`\beta=b_{n+1}`$ this shows by induction on $`n`$ that $`P_{n+1}`$ has only real and simple zeros and that $`P_{n+1}'P_n\gt0`$ at them. This is the direct part.

For the inverse part take $`\alpha=\beta=0`$. Then $`Q=w\hat P`$ with a monic polynomial $`\hat P`$. Here $`w=\sum_\lambda\varrho_\lambda\gt0`$, the degree of $`\hat P`$ is $`n-1`$, its zeros are real and simple, and $`\hat P'P\lt0`$ at them. Put $`w_n=w`$. If $`n=1`$, take $`b_1`$ as the zero of $`P`$. If $`n\ge2`$, choose $`b_n`$ such that $`\hat Q=(z-b_n)\hat P-P`$ has degree less than $`n-1`$. At the zeros of $`\hat P`$ we have $`\hat Q\hat P'=-P\hat P'\gt0`$. By induction, $`\hat P=P_{n-1}`$ and $`\hat Q=w_{n-1}P_{n-2}`$ for a path of length $`n-1`$. So $`P=(z-b_n)P_{n-1}-w_{n-1}P_{n-2}=P_n`$. ∎

*Proof of Theorem 3 (b).* Let $`w_{i,0},\dots,w_{i,n_i}`$ be the squared weights on the arm $`i`$ from $`u`$ to $`v`$. Let $`A_i^u`$ and $`A_i^v`$ be the characteristic polynomials of the interior of the arm without the vertex next to $`u`$ and without the vertex next to $`v`$, and zero if $`n_i=0`$. The expansion at the hubs gives

```math
N_u=(z-b_u)A-\sum_iw_{i,0}A_i^u\prod_{j\ne i}A_j,\qquad N_v=(z-b_v)A-\sum_iw_{i,n_i}A_i^v\prod_{j\ne i}A_j.\qquad\qquad (12)
```

By induction on the length of a path, at a zero $`\lambda`$ of $`A_i`$ we have $`w_{i,0}A_i^u(\lambda)\,w_{i,n_i}A_i^v(\lambda)=c_i^2`$.

Suppose first that $`L=N_u`$ and $`R=N_v`$ for a parameter as in (b). At a zero $`\lambda`$ of $`A_i`$ we have $`N_u(\lambda)=-w_{i,0}A_i^u(\lambda)\prod_{j\ne i}A_j(\lambda)`$. By Lemma 12, for the path in the opposite direction, $`A_i^u(\lambda)`$ has the sign of $`A_i'(\lambda)`$. Since $`A'(\lambda)=A_i'(\lambda)\prod_{j\ne i}A_j(\lambda)\ne0`$, we get $`L(\lambda)A'(\lambda)\lt0`$.

Now let $`L(\lambda)A'(\lambda)\lt0`$ at all zeros of $`A`$. By (12), at a zero $`\lambda`$ of $`A_i`$

```math
L(\lambda)R(\lambda)=N_u(\lambda)N_v(\lambda)=c_i^2\prod_{j\ne i}A_j(\lambda)^2\gt0.\qquad\qquad (13)
```

So also $`R(\lambda)A'(\lambda)\lt0`$. Let $`Q_i`$ be the polynomial of degree less than $`n_i`$ with $`Q_i(\lambda)=-R(\lambda)/\prod_{j\ne i}A_j(\lambda)`$ at the zeros of $`A_i`$. Then $`Q_iA_i'\gt0`$ at these zeros. Lemma 12 gives a path with the characteristic polynomial $`A_i`$ and with $`w_{i,n_i}A_i^v=Q_i`$. All its squared weights except $`w_{i,0}`$ are now fixed and positive, and we choose $`w_{i,0}\gt0`$ such that the product of all of them is $`c_i^2`$. For $`n_i=0`$ the arm is one edge with weight $`c_i`$. At a zero $`\lambda`$ of $`A_i`$ we get $`w_{i,0}A_i^u(\lambda)=c_i^2/Q_i(\lambda)=-L(\lambda)/\prod_{j\ne i}A_j(\lambda)`$ by (13). Choose $`b_u`$ and $`b_v`$ such that the second coefficients of $`N_u`$ and $`N_v`$ in (12) agree with those of $`L`$ and $`R`$. Then $`N_u-L`$ has degree less than $`\deg A`$ and vanishes at all zeros of $`A`$, so $`N_u=L`$. In the same way $`N_v=R`$. ∎

*Proof of Theorem 3 (c).* Let $`b_0`$ be the potential at the $`k`$ middle vertices. Then all $`A_i=z-b_0`$, $`c_i^2=\alpha_i\beta_i`$, and by (12)

```math
N_u=(z-b_0)^{k-1}\Bigl((z-b_u)(z-b_0)-\sum_i\alpha_i\Bigr),\qquad N_v=(z-b_0)^{k-1}\Bigl((z-b_v)(z-b_0)-\sum_i\beta_i\Bigr).
```

Put $`\gamma_i=\alpha_i\beta_i`$, $`\Sigma=\sum_i\alpha_i`$ and $`t=\sum_i\beta_i`$. By (a), $`\mathcal I(\theta)`$ contains all parameters with the same potential and with squared weights $`x_i`$ at $`u`$ and $`\gamma_i/x_i`$ at $`v`$, where $`x`$ is in the set

```math
S=\Bigl\{x\in(0,\infty)^k:\ \sum_ix_i=\Sigma,\ \sum_i\frac{\gamma_i}{x_i}=t\Bigr\}.
```

On the open simplex $`\sum_ix_i=\Sigma`$, $`x_i\gt0`$, of dimension $`k-1`$, the function $`\sum_i\gamma_i/x_i`$ is strictly convex and tends to infinity at the boundary. Its only critical point is the point where all $`\gamma_i/x_i^2`$ are equal. For $`x=\alpha`$ these numbers are $`\beta_i/\alpha_i`$, and by assumption they are not all equal. So $`t`$ is larger than the minimum. The set where the function is less than $`t`$ is a nonempty, bounded, open and convex set, and its boundary $`S`$ is a sphere of dimension $`k-2`$. It contains the point $`\alpha`$ of $`\theta`$. ∎

## 9. Remarks

1. Theorem 1 does not say how many points $`\mathcal I(\theta)`$ has, and it does not describe $`\mathcal I(\theta)`$ for the exceptional parameters. We do not know whether $`\mathcal I(\theta)`$ is a manifold for every $`\theta`$ if $`r\ge2`$.
2. Problem 10.9 of Avni, Breuer and Simon asks for a natural flow on the IsoDOS set. For $`r\ge2`$ and generic parameters, Theorem 1 shows that a continuous flow on this set is constant. We do not treat the question for other parameters.
3. An example for Theorem 3 (b): on $`K_{2,3}`$ the polynomial $`N_uN_v`$ has eight zeros, so there are 35 splittings into two halves. For the parameter in `numerics/partners.py` exactly 8 of them, with the original one, have the right signs.
4. Y. Watanabe, [arXiv 2611.29381](https://arxiv.org/abs/2611.29381), proved for loopless graphs that the curve of the solutions of (1) and (2) is irreducible for generic parameters. With this theorem one can also continue the relation (5) to all solutions. Our proof uses the algebraic independence in Step 2 of Proposition 7 instead.
