// The body of this file is generated from PROOF.md, so the formulas are in LaTeX notation (package mitex).
#import "@preview/mitex:0.2.7": mi, mitex
#set document(title: "IsoDOS sets of periodic Jacobi matrices on trees", author: "Constantin Mihai-Valentin", keywords: ("periodic Jacobi matrices", "universal cover", "density of states", "isospectral torus", "inverse spectral theory", "formal verification in Lean 4"))
#set page(paper: "a4", margin: (x: 2.3cm, y: 1.9cm), numbering: "1")
#set text(font: "New Computer Modern", size: 10.5pt, lang: "en")
#set par(justify: true, leading: 0.62em)
#set heading(numbering: "1.")
#show heading: set block(above: 1.4em, below: 0.8em)
#show heading: set text(size: 12pt)
#show link: set text(fill: rgb("#1f4e8c"))
#set math.equation(numbering: none)
#let eq(tag, body) = grid(columns: (1fr, auto, 1fr), align: (left, center + horizon, right + horizon), [], body, [(#tag)])
#let stmt(name, body) = block(width: 100%, above: 1.1em, below: 1.1em)[*#name.* #emph(body)]
#let proof(head, body) = block(above: 1.1em, below: 1.1em)[_#head._ #body #h(1fr) $square$]

#align(center)[
  #text(size: 15.5pt, weight: "bold")[IsoDOS sets of periodic Jacobi matrices on trees]
  #v(0.3em)
  On Problem 10.8 of Avni, Breuer and Simon, arXiv:1911.02612
  #v(0.3em)
  #text(size: 11.5pt)[Constantin Mihai-Valentin]
  #v(0.2em)
  #text(size: 9.5pt)[Draft of 27 December 2026 #sym.dot.c not refereed #sym.dot.c #link("https://github.com/mihai14feb/jacobi-trees-isodos-sets")[github.com/mihai14feb/jacobi-trees-isodos-sets]]
]
#v(0.6em)
#block(inset: (x: 1.1cm))[
  #set text(size: 9.8pt)
  *Abstract.* A potential on the vertices and positive weights on the edges of a finite connected graph define a periodic Jacobi matrix on the universal cover of the graph. The IsoDOS set of such parameters consists of all parameters with the same density of states. Avni, Breuer and Simon asked whether it is a manifold, and perhaps a torus. We show that for generic parameters it is a finite set if the graph has at least two independent cycles. If the graph has one cycle, of length $ell$, it is a manifold of dimension $ell - 1$ near generic parameters. On theta graphs we construct different parameters with the same density of states, and for some special parameters we find spheres in the IsoDOS set. The results are verified in Lean 4.

  *Keywords.* Periodic Jacobi matrices, universal cover, density of states, isospectral torus, inverse spectral theory, formal verification in Lean 4.
]

= The result

Let #mi(`G`) be a finite connected graph with vertex set #mi(`V`) and edge set #mi(`E`). Loops, parallel edges and leaves are allowed. Put #mi(`p=\lvert V\rvert `), #mi(`q=\lvert E\rvert `) and #mi(`r=q-p+1`), the number of independent cycles. A _parameter_ is a pair #mi(`\theta=(b,a)`) with a potential #mi(`b\in\mathbb R^V`) and weights #mi(`a\in(0,\infty)^E`). We lift #mi(`b`) and #mi(`a`) to the universal cover of #mi(`G`), which is a tree. This gives the periodic Jacobi operator

#mitex(`(H_\theta\psi)(x)=b_x\,\psi(x)+\sum_{e=xy}a_e\,\psi(y)`)


on the square summable functions on the tree. Its _density of states_ #mi(`dk_\theta`) is the average over #mi(`v\in V`) of the spectral measures of #mi(`H_\theta`) at a lift of #mi(`v`). The _IsoDOS set_ of #mi(`\theta`) is

#mitex(`\mathcal I(\theta)=\{\theta'\in\mathbb R^V\times(0,\infty)^E:\ dk_{\theta'}=dk_\theta\}.`)


N. Avni, J. Breuer and B. Simon @abs introduced this notion. Problem 10.8 of their paper asks: Is the IsoDOS set a manifold? Is it perhaps a torus? If #mi(`G`) is a cycle, the operator is a periodic Jacobi matrix on the integers, and for generic parameters the answer is the classical isospectral torus of dimension #mi(`p-1`).

_Generic_ means: outside the zero set of a nonzero polynomial in #mi(`(b,a)`). This is an open and dense set.

#stmt("Theorem 1")[Let #mi(`r\ge 2`). For generic #mi(`\theta`) the set #mi(`\mathcal I(\theta)`) is finite. More generally, for generic #mi(`\theta`) there are only finitely many pairs of a graph #mi(`G'`) with vertex set #mi(`V`) and edge set #mi(`E`) and a parameter on #mi(`G'`) with the density of states #mi(`dk_\theta`).]

#stmt("Theorem 2")[Let #mi(`r\le 1`). For generic #mi(`\theta`) with positive weights the set #mi(`\mathcal I(\theta)`) is, near #mi(`\theta`), a smooth submanifold. Its dimension is #mi(`p-1`) if #mi(`G`) is a tree, and #mi(`\ell-1`) if #mi(`G`) has exactly one cycle and this cycle has length #mi(`\ell`).]

So for generic parameters the IsoDOS set is a manifold near #mi(`\theta`) in all cases. But for #mi(`r\ge2`) it has dimension zero. It is not a torus of positive dimension, and every continuous flow on it is constant. Section 7 also describes the whole set #mi(`\mathcal I(\theta)`) for #mi(`r\le1`) and every #mi(`\theta`), by two characteristic polynomials.

The word generic cannot be dropped, and finite does not mean that #mi(`\theta`) is the only point. Both can be seen on theta graphs. Let #mi(`G`) have two vertices #mi(`u,v`), the _hubs_, that are joined by #mi(`k`) paths, the _arms_. The arm #mi(`i`) has #mi(`n_i\ge0`) interior vertices. Let #mi(`A_i`) be the characteristic polynomial of the Jacobi matrix of the interior of the arm #mi(`i`), let #mi(`c_i`) be the product of the weights along the arm #mi(`i`), and let #mi(`N_u`) and #mi(`N_v`) be the characteristic polynomials of the Jacobi matrices of #mi(`G-v`) and #mi(`G-u`). Put #mi(`A=\prod_i A_i`).

#stmt("Theorem 3")[Let #mi(`\theta`) be a parameter on a theta graph.

(a) Every parameter with the same #mi(`A_i`), the same #mi(`c_i`) and the same product #mi(`N_uN_v`) is in #mi(`\mathcal I(\theta)`).

(b) Suppose that all zeros of #mi(`A`) are simple. Let #mi(`L`) and #mi(`R`) be monic polynomials of the same degree with #mi(`LR=N_uN_v`). There is a parameter with the same #mi(`A_i`), the same #mi(`c_i`) and with #mi(`N_u=L`), #mi(`N_v=R`) if and only if #mi(`L(\lambda)A'(\lambda)\lt0`) at every zero #mi(`\lambda`) of #mi(`A`).

(c) Let #mi(`k\ge2`), let all arms have one interior vertex, and let the potentials at these #mi(`k`) vertices be equal. Let #mi(`\alpha_i`) and #mi(`\beta_i`) be the squares of the weights on the arm #mi(`i`) at #mi(`u`) and at #mi(`v`). If #mi(`(\alpha_i)`) and #mi(`(\beta_i)`) are not proportional, then #mi(`\mathcal I(\theta)`) contains an embedded sphere of dimension #mi(`k-2`) through #mi(`\theta`).]

By (a) and (b), the zeros of #mi(`N_uN_v`) can be split into two halves in several ways, and each splitting with the right signs gives a point of #mi(`\mathcal I(\theta)`). By (c), #mi(`\mathcal I(\theta)`) is infinite for some parameters on the complete bipartite graph #mi(`K_{2,3}`), which has #mi(`r=2`) and no leaves.

_Remarks on the setting._ Avni, Breuer and Simon consider graphs without leaves. Then #mi(`r=1`) means that #mi(`G`) is a cycle, #mi(`\ell=p`), and Theorem 2 gives the dimension of the classical torus. One can also fix the tree and the period #mi(`p`) and let the graph vary. Two finite graphs with the same universal cover have a common finite cover, by a theorem of F. T. Leighton @leighton, so they have the same quotient #mi(`q/p`). Hence Theorem 1 also covers this version of the question.

= The equations of the Green functions

Write #mi(`X=1/z`) and #mi(`w_e=a_e^2`). For a vertex #mi(`v`) with a lift #mi(`\tilde v`) and for an edge #mi(`e=ij`) with a lift #mi(`\tilde\imath\tilde\jmath`) put

#mitex(`g_v=\sum_{k\ge0}\langle\delta_{\tilde v},H_\theta^k\delta_{\tilde v}\rangle X^{k+1},\qquad f_e=a_e\sum_{k\ge0}\langle\delta_{\tilde\imath},H_\theta^k\delta_{\tilde\jmath}\rangle X^{k+1}.`)


These are the diagonal Green function and #mi(`a_e`) times the Green function between two neighbors, as power series in #mi(`X`). A closed walk on a tree crosses every edge the same number of times in both directions. So the coefficients are polynomials in #mi(`b`) and #mi(`w`). Let #mi(`F_v`) be the sum of #mi(`f_e`) over the edges at #mi(`v`), where a loop counts twice.

#stmt("Lemma 1")[For all vertices #mi(`v`) and all edges #mi(`e=ij`)

#eq(1, mitex(`g_v\,(1-Xb_v)=X\,(1+F_v),`))


#eq(2, mitex(`f_e\,(1+f_e)=w_e\,g_i\,g_j.`))
]

#proof("Proof")[Equation (1) is the equation #mi(`(z-H)G=1`) on the diagonal. Remove the lift of #mi(`e`) from the tree, and let #mi(`m`) be the diagonal Green function at #mi(`\tilde\jmath`) of the component that contains #mi(`\tilde\jmath`). The standard formulas for the removal of an edge are #mi(`f_e=w_eg_im`) and #mi(`g_j=m\,(1+f_e)`). Together they give (2).]


The equations have only one solution with #mi(`g_v(0)=0`) and #mi(`f_e(0)=0`): by (1) and by #mi(`f_e=w_eg_ig_j-f_e^2`), the coefficients of #mi(`X^{n+1}`) are determined by the coefficients up to #mi(`X^n`).

The measure #mi(`dk_\theta`) has compact support. So it is determined by its moments, and these are #mi(`\mu_k/p`) with

#mitex(`\mu_k=\sum_{v}\langle\delta_{\tilde v},H_\theta^k\delta_{\tilde v}\rangle\in\mathbb R[b,w],\qquad \sum_v g_v=\sum_{k\ge0}\mu_kX^{k+1}.`)


#stmt("Lemma 2")[Let #mi(`K`) be a field of characteristic zero, let #mi(`b\in K^V`) and #mi(`w\in(K\setminus\{0\})^E`), and let #mi(`g,f`) be the solution of (1) and (2) over #mi(`K`). Let #mi(`D`) be a derivation of #mi(`K`), applied to power series coefficient by coefficient, and let #mi(`\partial=X^2\,d/dX`). Then

#mitex(`\sum_vD g_v=\partial\Bigl(\sum_vD(b_v)\,g_v+\sum_e\frac{D(w_e)}{w_e}\,f_e\Bigr).`)
]

#proof("Proof")[Let #mi(`\delta_1,\delta_2`) be two derivations of the field of Laurent series. By (1), #mi(`1/X-b_v=(1+F_v)/g_v`). By (2), #mi(`\delta f_e\bigl(\tfrac1{f_e}+\tfrac1{1+f_e}\bigr)=\tfrac{\delta w_e}{w_e}+\tfrac{\delta g_i}{g_i}+\tfrac{\delta g_j}{g_j}`) for every derivation #mi(`\delta`). Hence

#mitex(`\sum_v\delta_1\bigl(\tfrac1X-b_v\bigr)\,\delta_2g_v=\sum_e\delta_1f_e\Bigl(\frac{\delta_2g_i}{g_i}+\frac{\delta_2g_j}{g_j}\Bigr)-\sum_v\frac{1+F_v}{g_v^2}\,\delta_1g_v\,\delta_2g_v ,`)


and so the expression

#mitex(`\sum_v\delta_1\bigl(\tfrac1X-b_v\bigr)\,\delta_2g_v+\sum_e\delta_1f_e\,\frac{\delta_2w_e}{w_e}`)


is symmetric in #mi(`\delta_1`) and #mi(`\delta_2`). Take #mi(`\delta_1=\partial`) and #mi(`\delta_2=D`). Since #mi(`\partial(1/X)=-1`), #mi(`\partial b=\partial w=0`) and #mi(`D(1/X)=0`), the symmetry says #mi(`-\sum_vDg_v+\sum_e\partial f_e\,D(w_e)/w_e=-\sum_vD(b_v)\,\partial g_v`).]


= Signs and contractions

Let #mi(`H(b,a)`) be the finite symmetric matrix on #mi(`\mathbb R^V`) with diagonal #mi(`b`) to which every edge #mi(`e=ij`) adds #mi(`a_e(E_{ij}+E_{ji})`). So a loop adds #mi(`2a_e`) to the diagonal. For signs #mi(`s\in\{\pm1\}^E`) let #mi(`sa`) be the weights #mi(`s_ea_e`). In this section the weights are arbitrary real numbers. Let #mi(`K(G;b,a)`) be the space of all #mi(`(\beta,\alpha)\in\mathbb R^V\times\mathbb R^E`) with

#eq(3, mitex(`\operatorname{tr}\bigl(H(b,sa)^k\,H(\beta,s\alpha)\bigr)=0\quad\text{for all signs } s \text{ and all } k\ge0.`))


These are the directions in which the traces of all powers of all matrices #mi(`H(b,sa)`) have derivative zero.

#stmt("Lemma 3")[If #mi(`\dim K(G;b,a)\le d`) at one point #mi(`(b,a)`), then this holds for generic #mi(`(b,a)`).]

#proof("Proof")[The conditions (3) are linear in #mi(`(\beta,\alpha)`) with coefficients that are polynomials in #mi(`(b,a)`). At the given point some minor of size #mi(`p+q-d`) is not zero.]


#stmt("Lemma 4")[Let #mi(`f`) be an edge of the graph #mi(`G'`) that joins two different vertices #mi(`x`) and #mi(`y`). Let #mi(`G=G'/f`) be the contracted graph, in which #mi(`f`) is removed and #mi(`y`) is identified with #mi(`x`).

(i) For every #mi(`(b,a)`) there is a point #mi(`(b',a')`) with #mi(`\dim K(G';b',a')\le\dim K(G;b,a)+1`).

(ii) Suppose that #mi(`G'`) has a closed trail at #mi(`x`) that avoids #mi(`y`). If all #mi(`b_v\ge0`) and all #mi(`a_e\gt0`), then there is a point #mi(`(b',a')`) with #mi(`\dim K(G';b',a')\le\dim K(G;b,a)`).]

A closed trail is a closed walk with at least one edge that uses no edge twice. A loop at #mi(`x`) is a closed trail.

#proof("Proof")[_The point._ Fix #mi(`c_1,c_2\gt0`) with #mi(`c_1^2+c_2^2=1`) and a large number #mi(`B`). Let #mi(`\psi=(c_1,c_2)`) and #mi(`n=(-c_2,c_1)`) be the rotated basis of the plane of #mi(`x`) and #mi(`y`). Put #mi(`k_x=c_1`), #mi(`k_y=c_2`), #mi(`\tau_x=-c_2/c_1`), #mi(`\tau_y=c_1/c_2`), and #mi(`k_v=1`), #mi(`\tau_v=0`) for the other vertices. We choose #mi(`b_v^{\prime}=b_v`) for #mi(`v\ne x,y`), #mi(`a_e^{\prime}=a_e/(k_ik_j)`) for the edges #mi(`e=ij\ne f`), and #mi(`b_x^{\prime},b_y^{\prime},a_f^{\prime}`) such that the potential at #mi(`x,y`) and the edge #mi(`f`) together give the block #mi(`b_x\psi\psi^T+Bnn^T`). For a vertex #mi(`v`) of #mi(`G'`) let #mi(`\hat e_v`) be the basis vector of its image in #mi(`G`), where #mi(`\psi`) plays the role of the vector of the vertex #mi(`x`) of #mi(`G`). Then #mi(`e_v/k_v=\hat e_v+\tau_vn`) for every vertex #mi(`v`). So in the rotated basis, with #mi(`n`) first, the matrix of #mi(`G'`) is

#mitex(`H'=\begin{pmatrix}B+\nu&h^T\\h&H\end{pmatrix},\qquad H=H(b,a),\quad \nu=\nu[a],\quad h=h[a],`)


where for #mi(`\alpha\in\mathbb R^E`) we write #mi(`\nu[\alpha]=\sum_{e=ij}2\alpha_e\tau_i\tau_j`) and #mi(`h[\alpha]=\sum_{e=ij}\alpha_e(\tau_j\hat e_i+\tau_i\hat e_j)`). Signs #mi(`s_e`) for the edges #mi(`e\ne f`) just replace #mi(`a`) by #mi(`sa`). We only use signs with #mi(`s_f=1`).

_The directions._ If #mi(`B\ne b_x`), every direction #mi(`(\beta',\alpha')`) on #mi(`G'`) has unique coordinates #mi(`(\beta,\alpha,\omega,\eta)`) with #mi(`(\beta,\alpha)\in\mathbb R^V\times\mathbb R^E`) and #mi(`\omega,\eta\in\mathbb R`): the direction of the block of #mi(`x,y`) is #mi(`\beta_x\psi\psi^T+\eta nn^T+\omega(b_x-B)(\psi n^T+n\psi^T)`), and #mi(`\beta_v^{\prime}=\beta_v`) for #mi(`v\neq x,y`), #mi(`\alpha_e^{\prime}=\bigl(\alpha_e-\omega a_e(\tau_i+\tau_j)\bigr)/(k_ik_j)`) for #mi(`e\neq f`). Here #mi(`\omega`) is the speed of the rotation of #mi(`\psi`) and #mi(`n`).

_The identity._ Put #mi(`R=(z-H)^{-1}`) and #mi(`Q=z-B-\nu-h^TRh`). Let #mi(`X_x`) be the sum of #mi(`a_e\hat e_j`) over the ends of edges #mi(`e\ne f`) at #mi(`x`), where #mi(`j`) is the other end of #mi(`e`), and let #mi(`X_y`) be the same for #mi(`y`). Then #mi(`h=\tau_xX_x+\tau_yX_y`). Put #mi(`m=(1+\tau_x^2)X_x+(1+\tau_y^2)X_y`) and

#mitex(`W=-\nu[a\sigma]-2h_x-2m^TRh,\qquad \sigma_e=\tau_i+\tau_j\ \text{ for } e=ij.`)


Let #mi(`\Delta'`) be the matrix #mi(`H(\beta',\alpha')`) of the direction with the coordinates #mi(`(\beta,\alpha,\omega,\eta)`), in the rotated basis, and let #mi(`\Delta=H(\beta,\alpha)`). Then

#eq(4, mitex(`Q\operatorname{tr}\bigl((z-H')^{-1}\Delta'\bigr)=\eta+\omega W+Q\operatorname{tr}(R\Delta)+\nu[\alpha]+2h^TRh[\alpha]+h^TR\Delta Rh.`))


To see this, write the inverse of #mi(`z-H'`) with the Schur complement #mi(`Q`). For #mi(`\omega=0`) this gives (4). Put #mi(`\rho=Rh`), and let #mi(`\rho_i`) be the coordinate of #mi(`\rho`) at the image of #mi(`i`). The coefficient of #mi(`\omega`) is

#mitex(`-\nu[a\sigma]-2\rho^Th[a\sigma]+2(b_x-B)\rho_x-Q\operatorname{tr}\bigl(R\,H(0,a\sigma)\bigr)-\rho^TH(0,a\sigma)\rho .`)


If #mi(`\tau_i\ne0`), then the image of #mi(`i`) is #mi(`x`). This gives

#mitex(`\operatorname{tr}\bigl(RH(0,a\sigma)\bigr)=2\rho_x,\qquad \rho^TH(0,a\sigma)\rho=2\rho_x\,h^T\rho,\qquad \nu\rho_x-\rho^Th[a\sigma]=-\sum_{e=ij}a_e(\tau_j^2\rho_i+\tau_i^2\rho_j).`)


So the terms with #mi(`B`) and with #mi(`h^T\rho`) cancel, and the coefficient of #mi(`\omega`) is #mi(`-\nu[a\sigma]-2(z-b_x)\rho_x-2\sum_{e=ij} a_e(\tau_j^2\rho_i+\tau_i^2\rho_j)`). The row #mi(`x`) of #mi(`(z-H)\rho=h`) is #mi(`(z-b_x)\rho_x=h_x+(X_x+X_y)^T\rho`), and the last sum is #mi(`(\tau_x^2X_x+\tau_y^2X_y)^T\rho`). Together this is #mi(`W`).

_The limit._ Suppose that #mi(`(\beta',\alpha')\in K(G';b',a')`). Then the left side of (4) is zero for all signs #mi(`s`) on #mi(`E`), as a power series in #mi(`X=1/z`). Write #mi(`(\beta,\alpha)=B^{-1}(\tilde\beta,\tilde\alpha)`). The right side of (4) becomes #mi(`L_0+B^{-1}L_1`) with two linear maps #mi(`L_0,L_1`) of #mi(`(\tilde\beta,\tilde\alpha,\omega,\eta)`) that do not depend on #mi(`B`), and

#mitex(`L_0=\eta+\omega W_s-\operatorname{tr}\bigl(R_s\,H(\tilde\beta,s\tilde\alpha)\bigr),`)


where the index #mi(`s`) means that #mi(`a`) is replaced by #mi(`sa`). For large #mi(`B`) the kernel of #mi(`L_0+B^{-1}L_1`) is not larger than the kernel of #mi(`L_0`). So #mi(`\dim K(G';b',a')\le\dim\ker L_0`) for large #mi(`B`). On #mi(`\ker L_0`) with #mi(`\omega=0`) the constant coefficient in #mi(`X`) gives #mi(`\eta=0`), and then #mi(`(\tilde\beta,\tilde\alpha)\in K(G;b,a)`). This proves (i).

_The closed trail._ For (ii) we show that #mi(`\omega=0`) on #mi(`\ker L_0`). Let #mi(`e_1,\dots,e_l`) be the edges of a closed trail at #mi(`x`) that avoids #mi(`y`). For a function of the signs, let the _trail coefficient_ be the coefficient of the monomial #mi(`s_{e_1}\cdots s_{e_l}`), after all squares #mi(`s_e^2`) are replaced by #mi(`1`). Look at the coefficient of #mi(`X^{l-1}`) in #mi(`L_0=0`). The term #mi(`\eta`) does not depend on #mi(`s`). In the trace the coefficient of #mi(`X^{l-1}`) is zero for #mi(`l=1`) and #mi(`\operatorname{tr}\bigl(H(b,sa)^{l-2}H(\tilde\beta,s\tilde\alpha)\bigr)`) for #mi(`l\ge2`). It has degree at most #mi(`l-1`) in #mi(`s`). So in both terms the trail coefficient is zero. For #mi(`l\ge2`) the coefficient of #mi(`X^{l-1}`) in #mi(`W_s`) is

#mitex(`-2\,\bigl((1+\tau_x^2)X_x+(1+\tau_y^2)X_y\bigr)^T H(b,sa)^{l-2}\,\bigl(\tau_xX_x+\tau_yX_y\bigr).`)


It has degree at most #mi(`l`) in #mi(`s`), so only products in which every edge of the trail occurs exactly once contribute to the trail coefficient. No edge of the trail ends at #mi(`y`), so the terms with #mi(`X_y`) do not contribute. The remaining term is #mi(`-2(1+\tau_x^2)\tau_x\,X_x^TH(b,sa)^{l-2}X_x`). Since #mi(`b\ge0`) and #mi(`a\gt0`), all products in it have coefficients #mi(`\ge0`), and the trail itself gives a positive one. So the trail coefficient of #mi(`W_s`) is not zero. For #mi(`l=1`) the trail is a loop #mi(`e`) at #mi(`x`), the constant coefficient of #mi(`W_s`) is #mi(`-\nu[sa\sigma]-2h_x`), and the coefficient of #mi(`s_e`) in it is #mi(`-4a_e\tau_x^3-4a_e\tau_x\ne0`). In both cases #mi(`\omega=0`).]


#stmt("Lemma 5")[Let #mi(`G`) be connected with #mi(`q\ge p+1`) and #mi(`p\ge2`), and suppose that #mi(`G`) has a loop or #mi(`p\ge3`). Then some edge joins two different vertices #mi(`x`) and #mi(`y`) such that there is a closed trail at #mi(`x`) that avoids #mi(`y`).]

#proof("Proof")[If there is a loop at #mi(`x`), take any edge from #mi(`x`) to another vertex. Now let #mi(`G`) have no loops and #mi(`p\ge3`). Some vertex #mi(`y_0`) has degree at most #mi(`q-p+1`). Otherwise #mi(`2q\ge p(q-p+2)`), that is, #mi(`(p-2)q\le(p-2)p`), which contradicts #mi(`q\ge p+1`). So #mi(`G-y_0`) has #mi(`p-1`) vertices and at least #mi(`p-1`) edges, and it contains a cycle #mi(`C`). Since #mi(`G`) is connected and #mi(`C`) avoids #mi(`y_0`), some edge joins a vertex #mi(`x`) of #mi(`C`) to a vertex #mi(`y`) outside #mi(`C`).]


#stmt("Proposition 6")[For generic #mi(`(b,a)`) the dimension of #mi(`K(G;b,a)`) is at most #mi(`p-1`) if #mi(`r=0`), at most #mi(`\ell-1`) if #mi(`r=1`) and #mi(`\ell`) is the length of the cycle, and it is #mi(`0`) if #mi(`r\ge2`).]

#proof("Proof")[By Lemma 3 one point is enough, and this point can always be moved to one with positive #mi(`b`) and #mi(`a`). We use induction on #mi(`p`). If #mi(`p=1`), then (3) with #mi(`k=0`) says #mi(`\beta+2\sum_es_e\alpha_e=0`) for all signs, so #mi(`K=0`). A contraction does not change #mi(`r`) and keeps the graph connected.

Let #mi(`r=0`) and #mi(`p\ge2`). Contract any edge and use Lemma 4 (i). There are #mi(`p-1`) steps.

Let #mi(`r=1`) and #mi(`p\ge2`). If #mi(`\ell\ge2`), contract an edge of the cycle and use Lemma 4 (i); the length of the cycle drops by one. If #mi(`\ell=1`), the cycle is a loop at a vertex #mi(`x`). Contract an edge from #mi(`x`) to another vertex and use Lemma 4 (ii); the length stays the same.

Let #mi(`r\ge2`) and #mi(`p\ge2`). If #mi(`G`) has a loop or #mi(`p\ge3`), use Lemma 5 and Lemma 4 (ii). It remains the graph with two vertices and #mi(`q\ge3`) parallel edges. Take #mi(`b_1\ne b_2`) and all #mi(`a_e=1`). For #mi(`k=0`) condition (3) is #mi(`\beta_1+\beta_2=0`). For #mi(`k=1`) it is #mi(`b_1\beta_1+b_2\beta_2+2\bigl(\sum_es_e\bigr)\bigl(\sum_es_e\alpha_e\bigr)=0`). The coefficient of #mi(`s_es_{e'}`) is #mi(`2(\alpha_e+\alpha_{e'})`). So #mi(`\alpha_e=-\alpha_{e'}`) for all pairs of different edges, and since there are at least three edges, #mi(`\alpha=0`). Then #mi(`(b_1-b_2)\beta_1=0`), so #mi(`\beta=0`).]


= No derivation kills all moments

Let #mi(`K_0=\mathbb R(b,w)`) be the field of rational functions in the #mi(`p+q`) variables #mi(`b_v,w_e`). The moments #mi(`\mu_k`) are elements of #mi(`\mathbb R[b,w]`).

#stmt("Proposition 7")[Let #mi(`r\ge2`). If a derivation #mi(`D`) of #mi(`K_0`) over #mi(`\mathbb R`) satisfies #mi(`D\mu_k=0`) for all #mi(`k`), then #mi(`D=0`).]

#proof("Proof")[Suppose that #mi(`D\ne0`).

_Step 1. A linear relation._ By Lemma 2 the power series #mi(`\sum_vD(b_v)g_v+\sum_e(D(w_e)/w_e)f_e`) is killed by #mi(`\partial`). Its constant coefficient is zero, so it is zero. After multiplication by a common denominator we get polynomials #mi(`B_v,\Gamma_e\in\mathbb R[b,w]`), not all zero, with

#eq(5, mitex(`\sum_vB_v(b,w)\,g_v+\sum_e\Gamma_e(b,w)\,f_e=0.`))


_Step 2. The relation at all points._ Consider the #mi(`p+q+1`) elements #mi(`1/X`), #mi(`g_v`), #mi(`f_e`) of the field of Laurent series over #mi(`K_0`). By (1) and (2),

#eq(6, mitex(`b_v=\frac1X-\frac{1+F_v}{g_v},\qquad w_e=\frac{f_e(1+f_e)}{g_ig_j}.`))


So these elements generate a field that contains the #mi(`p+q+1`) algebraically independent elements #mi(`1/X`), #mi(`b_v`), #mi(`w_e`). Hence they are algebraically independent over #mi(`\mathbb R`). Insert (6) into (5). This gives a rational identity between independent elements. So (5) holds for all real numbers #mi(`z`), #mi(`g_v\ne0`), #mi(`f_e`) if #mi(`b`) and #mi(`w`) are defined by (6) with #mi(`z`) in place of #mi(`1/X`).

_Step 3. Eigenvectors._ Let #mi(`z`) be real, let #mi(`u\in\mathbb R^V`) have no zero entry, and let #mi(`a\in\mathbb R^E`). For small #mi(`t\ne0`) use #mi(`g_v=u_v^2/t`) and #mi(`f_e=a_eu_iu_j/t`) in Step 2. By (6), for #mi(`t\to0`) the number #mi(`w_e`) tends to #mi(`a_e^2`), and #mi(`b_v`) tends to the value for which #mi(`H(b,a)u=zu`). Multiply (5) by #mi(`t`) and let #mi(`t\to0`). The result is

#eq(7, mitex(`u^T\Delta(b,a)\,u=0\quad\text{whenever } H(b,a)u=zu \text{ and } u \text{ has no zero entry},`))


where #mi(`\Delta(b,a)=H(\beta,\alpha)`) with #mi(`\beta_v=B_v(b,a^2)`) and #mi(`\alpha_e=\tfrac12a_e\Gamma_e(b,a^2)`).

_Step 4. Traces._ Put #mi(`T(z;b,a)=\operatorname{tr}\bigl(\operatorname{adj}(z-H(b,a))\,\Delta(b,a)\bigr)`). This is a polynomial in #mi(`z,b,a`) of degree less than #mi(`p`) in #mi(`z`). We claim that #mi(`T=0`). First let #mi(`H(b,a)u=zu`) with all #mi(`u_v\gt0`) and all #mi(`a_e\gt0`). The quadratic form of #mi(`z-H(b,a)`) is #mi(`y\mapsto\sum_{e=ij}a_eu_iu_j(y_i/u_i-y_j/u_j)^2`), so its kernel is spanned by #mi(`u`), since #mi(`G`) is connected. Hence the adjugate is a multiple of #mi(`uu^T`), and #mi(`T(z;b,a)=0`) by (7).

Suppose that #mi(`T\ne0`). For a variable #mi(`\varepsilon`) write #mi(`T(z;b,\varepsilon\rho)=\varepsilon^mT_0(z;b,\rho)+\varepsilon^{m+1}(\cdots)`) with a polynomial #mi(`T_0\ne0`). Fix a vertex #mi(`i`), numbers #mi(`\rho_e\gt0`) and a potential #mi(`b`) with #mi(`b_j\lt b_i`) for all #mi(`j\ne i`). Let #mi(`d_j`) be the distance from #mi(`j`) to #mi(`i`). Define #mi(`y_i=1`) and, by recursion on the distance,

#mitex(`y_j=\frac1{b_i-b_j}\sum_{e=jj',\ d_{j'}=d_j-1}\rho_e\,y_{j'}\gt0\qquad(j\ne i).`)


For #mi(`\varepsilon\gt0`) take #mi(`z=b_i`), #mi(`u_j=\varepsilon^{d_j}y_j`) and #mi(`a=\varepsilon\rho`), and let #mi(`b(\varepsilon)`) be the potential with #mi(`H(b(\varepsilon),a)u=zu`). Its entry at #mi(`j`) is #mi(`z-\sum_{e=jj'}\varepsilon^{1+d_{j'}-d_j}\rho_ey_{j'}/y_j`). So #mi(`b(\varepsilon)\to b`) for #mi(`\varepsilon\to0`). Since #mi(`T(b_i;b(\varepsilon),\varepsilon\rho)=0`), division by #mi(`\varepsilon^m`) and #mi(`\varepsilon\to0`) give #mi(`T_0(b_i;b,\rho)=0`). This holds on an open set of #mi(`(b,\rho)`), so the polynomial #mi(`T_0(b_i;b,\rho)`) is zero, for every vertex #mi(`i`). So #mi(`T_0`), as a polynomial in #mi(`z`) of degree less than #mi(`p`), has the #mi(`p`) different zeros #mi(`b_i`). Hence #mi(`T_0=0`), a contradiction.

_Step 5. The end._ Since #mi(`T=0`), the expansion of #mi(`(z-H)^{-1}`) in powers of #mi(`1/z`) gives #mi(`\operatorname{tr}\bigl(H(b,a)^k\Delta(b,a)\bigr)=0`) for all #mi(`k`) and all real #mi(`b,a`). Replace #mi(`a`) by #mi(`sa`) with signs #mi(`s`). The polynomials #mi(`B_v,\Gamma_e`) only depend on #mi(`a^2`), so #mi(`\Delta(b,sa)=H(\beta,s\alpha)`) with the same #mi(`\beta,\alpha`). Hence #mi(`(\beta,\alpha)\in K(G;b,a)`) for all #mi(`(b,a)`). By Proposition 6 this space is zero for generic #mi(`(b,a)`). So all #mi(`B_v`) and #mi(`\Gamma_e`) are zero, a contradiction.]


= Proof of Theorem 1

Let #mi(`r\ge2`), let #mi(`n=p+q`), and let #mi(`L\subseteq K_0`) be the field that is generated by all moments #mi(`\mu_k`). By Proposition 7 every derivation of #mi(`K_0`) over #mi(`L`) is zero. A finitely generated field extension of characteristic zero without nonzero derivations is algebraic @lang[Chapter VIII, Section 5]. So #mi(`K_0`) is algebraic over #mi(`L`), and there are #mi(`n`) moments #mi(`\mu_{k_1},\dots,\mu_{k_n}`) that are algebraically independent over #mi(`\mathbb R`).

#stmt("Proposition 8")[Let #mi(`r\ge2`), and let #mi(`G'`) be a finite graph with #mi(`p'`) vertices and #mi(`q'`) edges, connected or not, and let #mi(`p'+q'\le p+q`). For generic #mi(`\theta`) on #mi(`G`) there are only finitely many parameters #mi(`\theta'`) on #mi(`G'`) with #mi(`dk_{\theta'}=dk_\theta`).]

#proof("Proof")[Let #mi(`\mu_k^{\prime}\in\mathbb R[b',w']`) be the moments of #mi(`G'`), multiplied by #mi(`p/p'`). If #mi(`dk_{\theta'}=dk_\theta`), then #mi(`\mu_k^{\prime}(\theta')=\mu_k(\theta)`) for all #mi(`k`), and so #mi(`S(\mu_{k_1}^{\prime},\dots,\mu_{k_n}^{\prime})(\theta')=S(\mu_{k_1},\dots,\mu_{k_n})(\theta)`) for every polynomial #mi(`S`) in #mi(`n`) variables.

If #mi(`\mu_{k_1}^{\prime},\dots,\mu_{k_n}^{\prime}`) are algebraically dependent, take #mi(`S\ne0`) with #mi(`S(\mu_{k_1}^{\prime},\dots,\mu_{k_n}^{\prime})=0`). The polynomial #mi(`P=S(\mu_{k_1},\dots,\mu_{k_n})`) is not zero, and for #mi(`P(\theta)\ne0`) there is no #mi(`\theta'`) at all.

If they are independent, then #mi(`n\le p'+q'`), so equality holds and every variable #mi(`x`) among the #mi(`b_v^{\prime},w_e^{\prime}`) is a zero of a nonzero polynomial with coefficients in #mi(`\mathbb R[\mu_{k_1}^{\prime},\dots,\mu_{k_n}^{\prime}]`). Let #mi(`S_x(\mu_{k_1}^{\prime},\dots,\mu_{k_n}^{\prime})`) be its leading coefficient and let #mi(`S=\prod_xS_x\ne0`). Again #mi(`P=S(\mu_{k_1},\dots,\mu_{k_n})\ne0`). Let #mi(`P(\theta)\ne0`). The values of all these coefficients at #mi(`\theta'`) only depend on #mi(`\theta`), and the leading coefficients are not zero. So every coordinate of #mi(`(b',w')`) is one of finitely many numbers. Since the weights are positive, #mi(`w'`) determines #mi(`a'`).

Here #mi(`P`) is a nonzero polynomial in #mi(`b`) and #mi(`w=a^2`), so it is also a nonzero polynomial in #mi(`b`) and #mi(`a`).]


There are finitely many graphs with vertex set #mi(`V`) and edge set #mi(`E`). Apply Proposition 8 to each of them and multiply the polynomials. This proves Theorem 1. In particular, the finite nonempty set #mi(`\mathcal I(\theta)`) is not homeomorphic to a torus of positive dimension.

= Two tools

From now on we use the normalization #mi(`g_v=Xu_v`), so #mi(`u_v(0)=1`), and

#eq(8, mitex(`u_v\,(1-Xb_v)=1+F_v,\qquad f_e\,(1+f_e)=X^2w_e\,u_iu_j.`))


#stmt("Lemma 9")[Put #mi(`M=\prod_e(1+f_e)\big/\prod_vu_v`). Then #mi(`\sum_vu_v=p-X\,M'/M`). So the moments and the power series #mi(`M`) determine each other.]

#proof("Proof")[Let #mi(`\delta=X\,d/dX`). The first equation of (8) gives #mi(`(\delta u_v/u_v)(1+F_v)+(1+F_v)-u_v=\delta F_v`). The second one gives #mi(`f_e(\delta u_i/u_i+\delta u_j/u_j)=\delta f_e\bigl(1+\tfrac{f_e}{1+f_e}\bigr)-2f_e`). Sum the first equation over #mi(`v`) and use the second one:

#mitex(`\sum_v\frac{\delta u_v}{u_v}+\sum_e\delta f_e\Bigl(1+\frac{f_e}{1+f_e}\Bigr)+p-\sum_vu_v=2\sum_e\delta f_e .`)


Since #mi(`\tfrac{f}{1+f}=1-\tfrac1{1+f}`), this is #mi(`\sum_vu_v=p+\sum_v\delta u_v/u_v-\sum_e\delta f_e/(1+f_e)=p-\delta M/M`). The constant coefficient of #mi(`M`) is #mi(`1`).]


#stmt("Lemma 10")[Let #mi(`d,u_0,u,u_1,A_0,A_1`) be power series, let #mi(`d`) be invertible, and let #mi(`x,y`) be power series with #mi(`x(0)=y(0)=0`) and

#mitex(`ud=1+x+y,\qquad x(1+x)=A_0u_0u,\qquad y(1+y)=A_1uu_1 .`)


Then #mi(`h=x-\dfrac{A_0}{d}u_0=y-\dfrac{A_1}{d}u_1`), and #mi(`h(1+h)=\dfrac{A_0A_1}{d^2}u_0u_1`), and #mi(`(1+x)(1+y)=(1+h)\,ud`).]

#proof("Proof")[Put #mi(`\xi=A_0u_0/d`) and #mi(`\zeta=A_1u_1/d`). Then #mi(`x(1+x)=\xi(1+x+y)`) and #mi(`y(1+y)=\zeta(1+x+y)`). The difference of the two equations is #mi(`(x-y)(1+x+y)=(\xi-\zeta)(1+x+y)`), so #mi(`x-\xi=y-\zeta=h`). The first equation is #mi(`h(1+x)=\xi y`). With #mi(`x=h+\xi`) and #mi(`y=h+\zeta`) it becomes #mi(`h(1+h)=\xi\zeta`). With #mi(`\xi=x-h`) it becomes #mi(`h(1+x+y)=xy`), and this gives #mi(`(1+x)(1+y)=(1+h)(1+x+y)`).]


So a vertex of degree two can be removed as in a Schur complement: the two edges are replaced by one edge with the solution #mi(`h`), and the diagonal terms at the two neighbors change by #mi(`-A_0/d`) and #mi(`-A_1/d`).

= At most one cycle

Let #mi(`H=H(b,a)`). If #mi(`G`) has exactly one cycle, fix an edge #mi(`e_0=xy`) of the cycle, and let #mi(`H^-`) be the matrix #mi(`H(b,sa)`) in which only the sign of #mi(`e_0`) is changed.

#stmt("Proposition 11")[Let #mi(`\theta`) be a parameter on #mi(`G`).

(i) Let #mi(`G`) be a tree. Then #mi(`\mathcal I(\theta)`) is the set of all #mi(`\theta'`) with positive weights for which #mi(`H`) has the same characteristic polynomial as for #mi(`\theta`).

(ii) Let #mi(`G`) have exactly one cycle. Then #mi(`\mathcal I(\theta)`) is the set of all #mi(`\theta'`) with positive weights for which #mi(`H`) and #mi(`H^-`) have the same characteristic polynomials as for #mi(`\theta`).]

#proof("Proof")[(i) A tree is its own universal cover. So #mi(`\mu_k=\operatorname{tr}H^k`).

(ii) First a remark on trees. Let #mi(`N`) be the matrix with diagonal entries #mi(`d_v`) and entries #mi(`-Xa_e`) for the edges #mi(`e=ij`) of a tree, where the #mi(`d_v`) are power series with constant coefficient #mi(`1`). If #mi(`u,f`) solve #mi(`u_vd_v=1+F_v`) and #mi(`f_e(1+f_e)=X^2a_e^2u_iu_j`), then

#eq(9, mitex(`u_v=(N^{-1})_{vv},\qquad \prod_e(1+f_e)=\det N\cdot\prod_vu_v.`))


This is clear for one vertex. Let #mi(`y`) be a leaf with the edge #mi(`e`) and the neighbor #mi(`x`). Then #mi(`u_yd_y=1+f_e`), so #mi(`f_e=X^2a_e^2u_x/d_y`). Hence the other #mi(`u_v`) solve the equations of the tree without #mi(`y`) and with #mi(`d_x-X^2a_e^2/d_y`) in place of #mi(`d_x`). This is the Schur complement of #mi(`d_y`) in #mi(`N`), and (9) follows by induction.

Now let #mi(`G`) have one cycle, and let #mi(`u,f`) be the solution of (8). Put #mi(`F=f_{e_0}`) and #mi(`P^\pm=\det(1-XH^\pm)`) with #mi(`H^+=H`). Let #mi(`N`) be the matrix #mi(`1-XH`) without the edge #mi(`e_0`), minus #mi(`(F/u_x)E_{xx}+(F/u_y)E_{yy}`). Then the #mi(`u_v`) and the #mi(`f_e`) with #mi(`e\ne e_0`) solve the equations of the tree #mi(`G-e_0`) with the diagonal of #mi(`N`). Put #mi(`D=\det N`) and #mi(`\kappa=(N^{-1})_{xy}`). By (9), #mi(`(N^{-1})_{vv}=u_v`) and #mi(`M=D(1+F)`). The matrices #mi(`1-XH^\pm`) differ from #mi(`N`) only in the rows and columns #mi(`x,y`). With #mi(`X^2a_{e_0}^2u_xu_y=F(1+F)`) the determinant of a #mi(`2\times2`) matrix gives

#mitex(`P^\pm=D\Bigl(1+F+\frac{F\kappa^2}{u_xu_y}\mp2Xa_{e_0}\kappa\Bigr).`)


If #mi(`e_0`) is a loop, then #mi(`x=y`), #mi(`\kappa=u_x`), and the formula is also true. It follows that

#eq(10, mitex(`16M^2-8(P^++P^-)M+(P^+-P^-)^2=0.`))


At #mi(`X=0`) this is #mi(`16M^2-16M=0`). So there is only one solution with #mi(`M(0)=1`), and #mi(`P^+,P^-`) determine #mi(`M`). By Lemma 9 they determine the moments.

Conversely, let #mi(`\theta`) and #mi(`\theta'`) have the same moments, so the same #mi(`M`), and let #mi(`Q^\pm`) be the polynomials for #mi(`\theta'`). Let #mi(`\lambda`) be the largest eigenvalue of #mi(`H`). By Perron and Frobenius it is simple, and #mi(`\lambda-H^-`) is positive definite, because the sign of #mi(`e_0`) cannot be removed by a change of signs at the vertices. So #mi(`\det(z-H)\det(z-H^-)`) changes its sign at #mi(`z=\lambda`). Suppose that #mi(`P^++P^-\ne Q^++Q^-`). The difference of the two equations (10) shows that #mi(`M`) is a rational function. So the discriminant #mi(`256\,P^+P^-`) of (10) is the square of a rational function, and it cannot be negative on an interval, a contradiction. Hence #mi(`P^++P^-=Q^++Q^-`) and #mi(`(P^+-P^-)^2=(Q^+-Q^-)^2`). So either #mi(`P^\pm=Q^\pm`) or #mi(`P^\pm=Q^\mp`). In the second case the largest eigenvalue of #mi(`H`) for #mi(`\theta`) is the largest eigenvalue of #mi(`H^-`) for #mi(`\theta'`), which is smaller than the largest eigenvalue of #mi(`H`) for #mi(`\theta'`). By symmetry the opposite is also true, a contradiction.]


#proof("Proof of Theorem 2")[The characteristic polynomial of a matrix of size #mi(`p`) is determined by the traces of its powers with exponents #mi(`1,\dots,p`), and conversely. For a tree, #mi(`\mathcal I(\theta)`) is therefore given by the #mi(`p`) equations #mi(`\operatorname{tr}H^k=\text{const}`), #mi(`1\le k\le p`), for #mi(`2p-1`) variables. If #mi(`G`) has one cycle of length #mi(`\ell`), then #mi(`\operatorname{tr}H^k=\operatorname{tr}(H^-)^k`) for #mi(`k\lt\ell`), since a closed walk of length less than #mi(`\ell`) does not go around the cycle. So #mi(`\mathcal I(\theta)`) is given by the functions #mi(`\operatorname{tr}H^k`) with #mi(`1\le k\le p`) and #mi(`\operatorname{tr}(H^-)^k`) with #mi(`\ell\le k\le p`). These are #mi(`2p-\ell+1`) functions of #mi(`2p`) variables.

The derivative of #mi(`\operatorname{tr}H(b,sa)^k`) in the direction #mi(`(\beta,\alpha)`) is #mi(`k\operatorname{tr}\bigl(H(b,sa)^{k-1}H(\beta,s\alpha)\bigr)`). So the common kernel of the differentials of these functions is #mi(`K(G;b,a)`). Indeed, by the theorem of Cayley and Hamilton the conditions (3) with #mi(`k\lt p`) imply the others. The conditions for #mi(`H^-`) with #mi(`k\lt\ell-1`) agree with those for #mi(`H`), again because the closed walks are too short. And signs at the vertices change every #mi(`s`) into the trivial one or, if there is a cycle, into the one that only changes #mi(`e_0`). By Proposition 6 the dimension of the kernel is at most #mi(`(2p-1)-p=p-1`) for a tree and at most #mi(`2p-(2p-\ell+1)=\ell-1`) for one cycle, for generic #mi(`\theta`). So the differentials are linearly independent, and the implicit function theorem gives the claim.]


= Theta graphs

#proof("Proof of Theorem 3 (a)")[Let the interior vertices of the arm #mi(`i`) be #mi(`1,\dots,n_i`), from #mi(`u`) to #mi(`v`), and let #mi(`p_i=X^{n_i}A_i(1/X)`). Write #mi(`y_u`) and #mi(`y_v`) for the values of the solution of (8) at the two hubs. Remove the interior vertices one after the other with Lemma 10. The result is a system for the two hubs with one power series #mi(`h_i`) for every arm. Schur complements of the path give the coefficients:

#eq(11, mitex(`y_u\,\frac{N_u^*}{\prod_ip_i}=1+\sum_ih_i=y_v\,\frac{N_v^*}{\prod_ip_i},\qquad h_i(1+h_i)\,p_i^2=X^{2n_i+2}c_i^2\,y_uy_v,`))


where #mi(`N_u^*`) and #mi(`N_v^*`) are the polynomials #mi(`N_u,N_v`) in the variable #mi(`X=1/z`), multiplied by the power of #mi(`X`) that makes the constant coefficient #mi(`1`). For #mi(`N_u`) this is the expansion of the determinant at the hub #mi(`u`). Lemma 10 also gives

#mitex(`M=\frac{\prod_i(1+h_i)\,p_i}{y_uy_v}.`)


Put #mi(`\Pi=y_uy_v`). By (11), #mi(`\Pi\,N_u^*N_v^*=\bigl(1+\sum_ih_i\bigr)^2\prod_ip_i^2`). This equation and the equations for #mi(`h_i(1+h_i)`) determine #mi(`\Pi`) and all #mi(`h_i`), coefficient by coefficient. They only contain the #mi(`p_i`), the #mi(`c_i`) and the product #mi(`N_uN_v`). So these data determine #mi(`M`), and by Lemma 9 the moments.]


_Paths._ For (b) we need the inverse problem for a path. Let #mi(`b_1,\dots,b_n`) be real, let #mi(`w_1,\dots,w_n\gt0`), and define #mi(`P_0=1`), #mi(`P_1=z-b_1`) and

#mitex(`P_{j+1}=(z-b_{j+1})P_j-w_jP_{j-1}.`)


Then #mi(`P_n`) is the characteristic polynomial of the path with squared weights #mi(`w_1,\dots,w_{n-1}`), and #mi(`P_{n-1}`) belongs to the path without the last vertex.

#stmt("Lemma 12")[Let #mi(`P`) be monic of degree #mi(`n\ge1`) with #mi(`n`) different real zeros, and let #mi(`Q`) be a polynomial of degree less than #mi(`n`). There are such #mi(`b`) and #mi(`w`) with #mi(`P=P_n`) and #mi(`Q=w_nP_{n-1}`) if and only if #mi(`Q(\lambda)P'(\lambda)\gt0`) at all zeros #mi(`\lambda`) of #mi(`P`). Conversely, #mi(`P_n`) always has #mi(`n`) different real zeros.]

#proof("Proof")[Suppose that #mi(`Q(\lambda)P'(\lambda)\gt0`) at all zeros of #mi(`P`). Then #mi(`Q/P=\sum_\lambda\varrho_\lambda/(z-\lambda)`) with all #mi(`\varrho_\lambda\gt0`). For real #mi(`\alpha\ge0`) and #mi(`\beta`) consider #mi(`g=\alpha z-\beta-Q/P`). For nonreal #mi(`z`) the imaginary part of #mi(`g(z)`) is #mi(`\operatorname{Im}z\,\bigl(\alpha+\sum_\lambda\varrho_\lambda\lvert z-\lambda\rvert ^{-2}\bigr)\ne0`), and on the real line #mi(`g'\gt0`). So the numerator #mi(`S=(\alpha z-\beta)P-Q`) has only real and simple zeros, and #mi(`S'P\gt0`) at these zeros.

With #mi(`\alpha=1`) and #mi(`\beta=b_{n+1}`) this shows by induction on #mi(`n`) that #mi(`P_{n+1}`) has only real and simple zeros and that #mi(`P_{n+1}^{\prime}P_n\gt0`) at them. This is the direct part.

For the inverse part take #mi(`\alpha=\beta=0`). Then #mi(`Q=w\hat P`) with a monic polynomial #mi(`\hat P`). Here #mi(`w=\sum_\lambda\varrho_\lambda\gt0`), the degree of #mi(`\hat P`) is #mi(`n-1`), its zeros are real and simple, and #mi(`\hat P'P\lt0`) at them. Put #mi(`w_n=w`). If #mi(`n=1`), take #mi(`b_1`) as the zero of #mi(`P`). If #mi(`n\ge2`), choose #mi(`b_n`) such that #mi(`\hat Q=(z-b_n)\hat P-P`) has degree less than #mi(`n-1`). At the zeros of #mi(`\hat P`) we have #mi(`\hat Q\hat P'=-P\hat P'\gt0`). By induction, #mi(`\hat P=P_{n-1}`) and #mi(`\hat Q=w_{n-1}P_{n-2}`) for a path of length #mi(`n-1`). So #mi(`P=(z-b_n)P_{n-1}-w_{n-1}P_{n-2}=P_n`).]


#proof("Proof of Theorem 3 (b)")[Let #mi(`w_{i,0},\dots,w_{i,n_i}`) be the squared weights on the arm #mi(`i`) from #mi(`u`) to #mi(`v`). Let #mi(`A_i^u`) and #mi(`A_i^v`) be the characteristic polynomials of the interior of the arm without the vertex next to #mi(`u`) and without the vertex next to #mi(`v`), and zero if #mi(`n_i=0`). The expansion at the hubs gives

#eq(12, mitex(`N_u=(z-b_u)A-\sum_iw_{i,0}A_i^u\prod_{j\ne i}A_j,\qquad N_v=(z-b_v)A-\sum_iw_{i,n_i}A_i^v\prod_{j\ne i}A_j.`))


By induction on the length of a path, at a zero #mi(`\lambda`) of #mi(`A_i`) we have #mi(`w_{i,0}A_i^u(\lambda)\,w_{i,n_i}A_i^v(\lambda)=c_i^2`).

Suppose first that #mi(`L=N_u`) and #mi(`R=N_v`) for a parameter as in (b). At a zero #mi(`\lambda`) of #mi(`A_i`) we have #mi(`N_u(\lambda)=-w_{i,0}A_i^u(\lambda)\prod_{j\ne i}A_j(\lambda)`). By Lemma 12, for the path in the opposite direction, #mi(`A_i^u(\lambda)`) has the sign of #mi(`A_i^{\prime}(\lambda)`). Since #mi(`A'(\lambda)=A_i^{\prime}(\lambda)\prod_{j\ne i}A_j(\lambda)\ne0`), we get #mi(`L(\lambda)A'(\lambda)\lt0`).

Now let #mi(`L(\lambda)A'(\lambda)\lt0`) at all zeros of #mi(`A`). By (12), at a zero #mi(`\lambda`) of #mi(`A_i`)

#eq(13, mitex(`L(\lambda)R(\lambda)=N_u(\lambda)N_v(\lambda)=c_i^2\prod_{j\ne i}A_j(\lambda)^2\gt0.`))


So also #mi(`R(\lambda)A'(\lambda)\lt0`). Let #mi(`Q_i`) be the polynomial of degree less than #mi(`n_i`) with #mi(`Q_i(\lambda)=-R(\lambda)/\prod_{j\ne i}A_j(\lambda)`) at the zeros of #mi(`A_i`). Then #mi(`Q_iA_i^{\prime}\gt0`) at these zeros. Lemma 12 gives a path with the characteristic polynomial #mi(`A_i`) and with #mi(`w_{i,n_i}A_i^v=Q_i`). All its squared weights except #mi(`w_{i,0}`) are now fixed and positive, and we choose #mi(`w_{i,0}\gt0`) such that the product of all of them is #mi(`c_i^2`). For #mi(`n_i=0`) the arm is one edge with weight #mi(`c_i`). At a zero #mi(`\lambda`) of #mi(`A_i`) we get #mi(`w_{i,0}A_i^u(\lambda)=c_i^2/Q_i(\lambda)=-L(\lambda)/\prod_{j\ne i}A_j(\lambda)`) by (13). Choose #mi(`b_u`) and #mi(`b_v`) such that the second coefficients of #mi(`N_u`) and #mi(`N_v`) in (12) agree with those of #mi(`L`) and #mi(`R`). Then #mi(`N_u-L`) has degree less than #mi(`\deg A`) and vanishes at all zeros of #mi(`A`), so #mi(`N_u=L`). In the same way #mi(`N_v=R`).]


#proof("Proof of Theorem 3 (c)")[Let #mi(`b_0`) be the potential at the #mi(`k`) middle vertices. Then all #mi(`A_i=z-b_0`), #mi(`c_i^2=\alpha_i\beta_i`), and by (12)

#mitex(`N_u=(z-b_0)^{k-1}\Bigl((z-b_u)(z-b_0)-\sum_i\alpha_i\Bigr),\qquad N_v=(z-b_0)^{k-1}\Bigl((z-b_v)(z-b_0)-\sum_i\beta_i\Bigr).`)


Put #mi(`\gamma_i=\alpha_i\beta_i`), #mi(`\Sigma=\sum_i\alpha_i`) and #mi(`t=\sum_i\beta_i`). By (a), #mi(`\mathcal I(\theta)`) contains all parameters with the same potential and with squared weights #mi(`x_i`) at #mi(`u`) and #mi(`\gamma_i/x_i`) at #mi(`v`), where #mi(`x`) is in the set

#mitex(`S=\Bigl\{x\in(0,\infty)^k:\ \sum_ix_i=\Sigma,\ \sum_i\frac{\gamma_i}{x_i}=t\Bigr\}.`)


On the open simplex #mi(`\sum_ix_i=\Sigma`), #mi(`x_i\gt0`), of dimension #mi(`k-1`), the function #mi(`\sum_i\gamma_i/x_i`) is strictly convex and tends to infinity at the boundary. Its only critical point is the point where all #mi(`\gamma_i/x_i^2`) are equal. For #mi(`x=\alpha`) these numbers are #mi(`\beta_i/\alpha_i`), and by assumption they are not all equal. So #mi(`t`) is larger than the minimum. The set where the function is less than #mi(`t`) is a nonempty, bounded, open and convex set, and its boundary #mi(`S`) is a sphere of dimension #mi(`k-2`). It contains the point #mi(`\alpha`) of #mi(`\theta`).]

= Formal verification

Theorems 1, 2 and 3 are verified in Lean 4 with Mathlib, both v4.35.0. The formal proof follows the steps above and uses only Mathlib. The main statements are:

#block(fill: luma(246), inset: 9pt, radius: 3pt, width: 100%, breakable: false)[
  #set text(size: 8.3pt)
  #set par(justify: false)
```lean
def isoDos (θ : (V → ℝ) × (E → ℝ)) : Set ((V → ℝ) × (E → ℝ)) :=
  {θ' | (∀ e, 0 < θ'.2 e) ∧
    ∀ f : ℝ → ℝ, Continuous f → G.dos θ'.1 θ'.2 f = G.dos θ.1 θ.2 f}

theorem finite_isoDos (hG : G.Connected) (hq : Fintype.card V + 1 ≤ Fintype.card E) :
    ∃ P : MvPolynomial (V ⊕ E) ℝ, P ≠ 0 ∧ ∀ θ : (V → ℝ) × (E → ℝ),
      MvPolynomial.eval (Sum.elim θ.1 θ.2) P ≠ 0 → (G.isoDos θ).Finite

theorem generic_dimension [Nonempty V] (hG : G.Connected) :
    ∃ P : MvPolynomial (V ⊕ E) ℝ, P ≠ 0 ∧ ∀ θ : (V → ℝ) × (E → ℝ), (∀ e, 0 < θ.2 e) →
      MvPolynomial.eval (Sum.elim θ.1 θ.2) P ≠ 0 →
        IsSubmanifoldAt (G.isoDos θ) θ G.isoDosDim
```
]

Here `G.dos b a f` is the integral of $f$ against the density of states. It is defined with the continuous functional calculus of the operator $H_theta$ on the square summable functions on the universal cover. The number `G.isoDosDim` is $p - 1$ for a tree, $ell - 1$ for a graph with one cycle, and $0$ otherwise. `IsSubmanifoldAt S θ d` says that a smooth chart with smooth inverse maps the set `S` near `θ` to a $d$-dimensional coordinate plane.

The proofs use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. They were also accepted by `nanoda`, a type checker that is independent of Lean. The remark on graphs with the same universal cover in Section 1 is not part of the formal proof.

#block(width: 100%)[#set par(justify: false)
#set text(size: 9.2pt)
#align(center, table(columns: 2, align: (left, left), stroke: none, inset: (x: 9pt, y: 3pt),
  table.hline(stroke: 0.7pt),
  [*In this note*], [*In Lean* (namespace `IsoDos`)],
  table.hline(stroke: 0.4pt),
  [Theorem 1], [`finite_isoDos`, `finite_isoDos_all`, `generic_isoDos`],
  [Theorem 2], [`tree_dimension`, `cycle_dimension`, `generic_dimension`],
  [Theorem 3], [`theta_partners`, `theta_regroup_iff`, `sphere_isoDos`],
  [Lemma 1], [`exists_solution`],
  [Lemma 2, Step 1 of Proposition 7], [`relation`],
  [Lemma 3], [`kerS_generic`],
  [Lemma 4], [`key_identity`, `finrank_kerS_contract`, `finrank_ker_L0_le_succ`, `finrank_ker_L0_le`],
  [Lemma 5], [`exists_contractible`],
  [Proposition 6], [`finrank_tree_aux`, `finrank_cycle_aux`, `exists_inj`],
  [Proposition 7], [`real_identity`, `dense`, `trace_eq_zero`, `derivation_eq_zero`],
  [Proposition 8], [`exists_poly`, `finite_system`, `finite_isoDos_other`],
  [No torus for $r >= 2$], [`generic_not_torus`],
  [Lemma 9, Lemma 10], [`trace_formula`, `integrate_out`],
  [Proposition 11], [`tree_inverse`, `cycle_quadratic`, `mem_isoDos_tree`, `mem_isoDos_cycle`],
  [Equations (11), uniqueness], [`theta_reduce`, `reduced_unique`],
  [Lemma 12], [`path_forward`, `path_inverse`],
  table.hline(stroke: 0.7pt)))]

= Remarks

+ Theorem 1 does not say how many points #mi(`\mathcal I(\theta)`) has, and it does not describe #mi(`\mathcal I(\theta)`) for the exceptional parameters. We do not know whether #mi(`\mathcal I(\theta)`) is a manifold for every #mi(`\theta`) if #mi(`r\ge2`).
+ Problem 10.9 of Avni, Breuer and Simon asks for a natural flow on the IsoDOS set. For #mi(`r\ge2`) and generic parameters, Theorem 1 shows that a continuous flow on this set is constant. We do not treat the question for other parameters.
+ An example for Theorem 3 (b): on #mi(`K_{2,3}`) the polynomial #mi(`N_uN_v`) has eight zeros, so there are 35 splittings into two halves. For the parameter in `numerics/partners.py` exactly 8 of them, with the original one, have the right signs.
+ Y. Watanabe @watanabe proved for loopless graphs that the curve of the solutions of (1) and (2) is irreducible for generic parameters. With this theorem one can also continue the relation (5) to all solutions. Our proof uses the algebraic independence in Step 2 of Proposition 7 instead.
+ On 27 December 2026 we searched arXiv, Zenodo, GitHub and the web for an earlier answer to the problem and found none. We may have missed one.
+ The mathematics and the code were developed with AI assistance.

#set text(size: 9.2pt)
#bibliography("refs.yml", title: "References", style: "ieee")
