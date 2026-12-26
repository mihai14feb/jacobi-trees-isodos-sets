# IsoDOS sets of periodic Jacobi matrices on trees

An answer to Problem 10.8 of N. Avni, J. Breuer and B. Simon for generic parameters, verified in Lean 4.

* **Paper:** [paper/jacobi-trees-isodos-sets.pdf](paper/jacobi-trees-isodos-sets.pdf) (10 pages). The same proof is in [PROOF.md](PROOF.md).
* **Lean 4:** the final statements are `finite_isoDos` in [lean/IsoDos/Main.lean](lean/IsoDos/Main.lean) and `generic_dimension` in [lean/IsoDos/Solution.lean](lean/IsoDos/Solution.lean).

**Status (27 December 2026).** All theorems below are proved in Lean 4 with Mathlib. The code contains no `sorry` and uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The independent type checker `nanoda` accepted the whole project (68059 declarations, including the parts of Mathlib that are used). No human expert has reviewed the work yet. We searched arXiv, Zenodo, GitHub and the web for an earlier answer and found none, but we may have missed one.

## The statement

Let $`G`$ be a finite connected graph with $`p`$ vertices and $`q`$ edges. Loops, parallel edges and leaves are allowed. A potential $`b`$ on the vertices and positive weights $`a`$ on the edges define a periodic Jacobi matrix $`H_\theta`$, $`\theta=(b,a)`$, on the universal cover of $`G`$, which is a tree. The *IsoDOS set* of $`\theta`$ consists of all parameters on $`G`$ with the same density of states.

Problem 10.8 of *Periodic Jacobi matrices on trees* ([arXiv 1911.02612](https://arxiv.org/abs/1911.02612)) asks: Is the IsoDOS set a manifold? Is it perhaps a torus?

> **Theorem 1.** If $`G`$ has at least two independent cycles, then the IsoDOS set is finite for generic parameters. This is still true if the graph may vary and only its numbers of vertices and edges are fixed.
>
> **Theorem 2.** If $`G`$ is a tree, then the IsoDOS set is a smooth manifold of dimension $`p-1`$ near generic parameters. If $`G`$ has exactly one cycle, of length $`\ell`$, the dimension is $`\ell-1`$.
>
> **Theorem 3.** On theta graphs, which consist of two vertices joined by several paths, the IsoDOS set can contain several points for the same $`\theta`$, and there is an explicit rule for finding such points. For some special parameters on the complete bipartite graph $`K_{2,k}`$, $`k\ge3`$, it contains a sphere of dimension $`k-2`$. So the word generic cannot be dropped.

*Generic* means outside the zero set of a nonzero polynomial, which is an open and dense set. So for generic parameters the IsoDOS set is a manifold near $`\theta`$, but with at least two independent cycles its dimension is zero, and it is not a torus of positive dimension.

What is not answered: we do not know whether the IsoDOS set is a manifold for *every* parameter when $`G`$ has at least two independent cycles, or how many points it has in the generic case.

In Lean:

```lean
def isoDos (θ : (V → ℝ) × (E → ℝ)) : Set ((V → ℝ) × (E → ℝ)) :=
  {θ' | (∀ e, 0 < θ'.2 e) ∧ ∀ f : ℝ → ℝ, Continuous f → G.dos θ'.1 θ'.2 f = G.dos θ.1 θ.2 f}

theorem finite_isoDos (hG : G.Connected) (hq : Fintype.card V + 1 ≤ Fintype.card E) :
    ∃ P : MvPolynomial (V ⊕ E) ℝ, P ≠ 0 ∧ ∀ θ : (V → ℝ) × (E → ℝ),
      MvPolynomial.eval (Sum.elim θ.1 θ.2) P ≠ 0 → (G.isoDos θ).Finite

theorem generic_dimension [Nonempty V] (hG : G.Connected) :
    ∃ P : MvPolynomial (V ⊕ E) ℝ, P ≠ 0 ∧ ∀ θ : (V → ℝ) × (E → ℝ), (∀ e, 0 < θ.2 e) →
      MvPolynomial.eval (Sum.elim θ.1 θ.2) P ≠ 0 → IsSubmanifoldAt (G.isoDos θ) θ G.isoDosDim
```

Here `G.dos b a f` is the integral of `f` against the density of states. It is defined in [Dos.lean](lean/IsoDos/Dos.lean) with the continuous functional calculus of the operator on the square summable functions on the universal cover. `G.isoDosDim` is $`p-1`$ for a tree, $`\ell-1`$ for a graph with one cycle and $`0`$ otherwise.

## The idea

1. The moments of the density of states are polynomials in $`b`$ and $`a^2`$. The IsoDOS set is generically finite if these polynomials generate a field over which all variables are algebraic. For this it is enough that no nonzero derivation kills all moments.
2. A derivation that kills all moments gives a linear relation between the Green functions $`G_{vv}`$ and $`a_eG_{ij}`$. These functions are algebraically independent, so the relation holds at all points that satisfy the algebraic equations of the Green functions.
3. In a limit, the relation becomes a statement about eigenvectors of the finite Jacobi matrix, and then about the traces of all powers of all matrices $`H(b,sa)`$, where $`s`$ is a choice of signs on the edges.
4. For graphs with at least two independent cycles, no direction in the space of parameters is orthogonal to all these traces. The proof contracts one edge at a time. The same induction gives the dimensions in Theorem 2.
5. For graphs with one cycle, the density of states is determined by two characteristic polynomials, those of $`H`$ and of the matrix with one sign on the cycle changed. They are found from a quadratic equation.
6. For theta graphs, the arms can be integrated out. The density of states depends on the two hubs only through the product of two polynomials, and the zeros of this product can be regrouped.

## Statements and Lean names

| Statement | Paper | Lean 4 |
| --- | --- | --- |
| The IsoDOS set is generically finite | Theorem 1 | [`finite_isoDos`, `generic_isoDos`](lean/IsoDos/Main.lean) |
| The same for all graphs of the same size | Theorem 1, Proposition 8 | [`finite_isoDos_all`, `finite_isoDos_other`](lean/IsoDos/Other.lean) |
| It is not a torus of positive dimension | Section 5 | [`generic_not_torus`](lean/IsoDos/Solution.lean) |
| Dimensions for trees and for one cycle | Theorem 2 | [`tree_dimension`, `cycle_dimension`](lean/IsoDos/Dimension.lean) |
| All three cases in one statement | Theorems 1 and 2 | [`generic_dimension`](lean/IsoDos/Solution.lean) |
| Trees: the characteristic polynomial decides | Proposition 11 | [`mem_isoDos_tree`](lean/IsoDos/CycleFibre.lean) |
| One cycle: two characteristic polynomials decide | Proposition 11 | [`mem_isoDos_cycle`](lean/IsoDos/CycleFibre.lean) |
| Partners on theta graphs | Theorem 3 (a) | [`theta_partners`](lean/IsoDos/Partners.lean) |
| Regrouping of the zeros | Theorem 3 (b) | [`theta_regroup_iff`, `theta_regroup`](lean/IsoDos/Regroup.lean) |
| Spheres for special parameters | Theorem 3 (c) | [`sphere_isoDos`](lean/IsoDos/Sphere.lean) |
| Inverse problem for a path | Lemma 12 | [`path_forward`, `path_inverse`](lean/IsoDos/Inverse.lean) |

The directory [numerics](numerics) contains Python scripts that check some of the formulas and examples. The proof does not depend on them. `contraction.py` and `one_cycle.py` check identities of the paper in exact arithmetic, `rank.py` computes the dimensions of Theorems 1 and 2 for some graphs modulo a prime, `partners.py` and `sphere.py` compute the examples on $`K_{2,3}`$. `partners.py` needs the package `mpmath`.

## Earlier work

* N. Avni, J. Breuer and B. Simon, *Periodic Jacobi matrices on trees*, Adv. Math. 370 (2020), 107241, [arXiv 1911.02612](https://arxiv.org/abs/1911.02612). They introduced the IsoDOS set and asked the question. For a cycle, the periodic Jacobi matrices on the integers and their isospectral tori are classical.
* Y. Watanabe, *Gaussian belief propagation and periodic Jacobi matrices on trees*, [arXiv 2611.29381](https://arxiv.org/abs/2611.29381). It studies the algebraic curve of the Green functions. Our proof does not use its results.

## Checking the proof

Install [elan](https://github.com/leanprover/elan) and run

```
cd lean
lake exe cache get
lake build
```

The project uses Lean 4.35.0 and Mathlib v4.35.0. To see the axioms, add `#print axioms IsoDos.Multigraph.finite_isoDos` and `#print axioms IsoDos.Multigraph.generic_dimension` at the end of a file that imports `IsoDos`.

The mathematics and the code were developed with AI assistance. The repository is licensed under the Apache License 2.0. Corrections are welcome as issues.
