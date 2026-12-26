import IsoDos.Dos
import IsoDos.FiniteFibre

/-!
# The IsoDOS set is generically finite

`G` is a finite connected multigraph with `p` vertices and `q ≥ p + 1` edges; loops and parallel edges are allowed. The parameters are a potential
`b v` for every vertex and a weight `a e > 0` for every edge. The IsoDOS set of `(b, a)` consists of the parameters on the same graph whose lifted
Jacobi operators on the universal cover have the same density of states.

* `finite_isoDos`: there is a nonzero polynomial `P` in the parameters such that the IsoDOS set of `(b, a)` is finite whenever `P (b, a) ≠ 0`.
* `generic_isoDos`: the IsoDOS set is finite for all parameters in an open and dense set.

This answers Problem 10.8 of N. Avni, J. Breuer, B. Simon, *Periodic Jacobi matrices on trees*, for graphs with at least two independent cycles
and generic parameters.
-/

open Finset

namespace IsoDos.Multigraph

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Multigraph V E)

/-- The IsoDOS set: the parameters with positive weights that have the same density of states. -/
def isoDos (θ : (V → ℝ) × (E → ℝ)) : Set ((V → ℝ) × (E → ℝ)) :=
  {θ' | (∀ e, 0 < θ'.2 e) ∧ ∀ f : ℝ → ℝ, Continuous f → G.dos θ'.1 θ'.2 f = G.dos θ.1 θ.2 f}

theorem eval_mom (b : V → ℝ) (a : E → ℝ) (k : ℕ) :
    MvPolynomial.eval (Sum.elim b fun e => a e ^ 2) (G.mom k) = ∑ v, G.walkMoment v b (fun γ => a γ.1) k := by
  obtain ⟨g, f, -, -, -, -, h⟩ := G.exists_solution b fun e => a e ^ 2
  rw [mom, map_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [map_walkMoment, ← h (fun γ => a γ.1) (fun γ => by rw [rev_fst, sq]), h (cc fun e => a e ^ 2) (cc_mul _)]
  congr 1
  · funext v; simp
  · funext γ; unfold cc; split_ifs <;> simp

/-- **The IsoDOS set is generically finite.** -/
theorem finite_isoDos (hG : G.Connected) (hq : Fintype.card V + 1 ≤ Fintype.card E) :
    ∃ P : MvPolynomial (V ⊕ E) ℝ, P ≠ 0 ∧ ∀ θ : (V → ℝ) × (E → ℝ), MvPolynomial.eval (Sum.elim θ.1 θ.2) P ≠ 0 → (G.isoDos θ).Finite := by
  obtain ⟨P, hP0, hP⟩ := G.finite_fibre hG hq
  refine ⟨sqs P, fun h => hP0 (sqs_eq_zero h), fun θ hθ => ?_⟩
  rw [eval_sqs] at hθ
  obtain ⟨e⟩ := Fintype.card_pos_iff.1 (show 0 < Fintype.card E by omega)
  have hV : (Fintype.card V : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (Fintype.card_pos_iff.2 ⟨G.fst e⟩).ne')
  refine Set.Finite.of_injOn (f := fun θ' : (V → ℝ) × (E → ℝ) => (Sum.elim θ'.1 fun e => θ'.2 e ^ 2 : V ⊕ E → ℝ)) ?_
    (fun θ₁ h₁ θ₂ h₂ h => ?_) (hP _ hθ)
  · intro θ' hθ' k
    change MvPolynomial.eval (Sum.elim θ'.1 fun e => θ'.2 e ^ 2) _ = _
    rw [eval_mom, eval_mom]
    have := hθ'.2 (fun x => x ^ k) (continuous_pow k)
    rw [dos_pow, dos_pow] at this
    exact mul_left_cancel₀ hV this
  · refine Prod.ext (funext fun v => congrFun h (.inl v)) (funext fun e => ?_)
    exact (pow_left_inj₀ (h₁.1 e).le (h₂.1 e).le two_ne_zero).1 (congrFun h (.inr e))

/-- The IsoDOS set is finite for all parameters in an open and dense set. -/
theorem generic_isoDos (hG : G.Connected) (hq : Fintype.card V + 1 ≤ Fintype.card E) :
    ∃ U : Set ((V → ℝ) × (E → ℝ)), IsOpen U ∧ Dense U ∧ ∀ θ ∈ U, (G.isoDos θ).Finite := by
  obtain ⟨P, hP0, hP⟩ := G.finite_isoDos hG hq
  have hc : Continuous fun θ : (V → ℝ) × (E → ℝ) => MvPolynomial.eval (Sum.elim θ.1 θ.2) P := by
    refine (MvPolynomial.continuous_eval P).comp (continuous_pi fun i => ?_)
    cases i with
    | inl v => exact (continuous_apply v).comp continuous_fst
    | inr e => exact (continuous_apply e).comp continuous_snd
  refine ⟨{θ | MvPolynomial.eval (Sum.elim θ.1 θ.2) P ≠ 0}, isOpen_ne_fun hc continuous_const, fun θ => Metric.mem_closure_iff.2 fun ε hε => ?_, fun θ hθ => hP θ hθ⟩
  by_contra hcon
  push Not at hcon
  refine hP0 (MvPolynomial.funext_set (fun i => Set.Ioo (Sum.elim θ.1 θ.2 i - ε) (Sum.elim θ.1 θ.2 i + ε)) (fun i => Set.Ioo_infinite (by linarith)) fun x hx => ?_)
  have hx' : (Sum.elim (fun v => x (.inl v)) fun e => x (.inr e)) = x := funext fun i => by cases i <;> rfl
  rw [map_zero]
  by_contra h
  refine absurd (hcon (fun v => x (.inl v), fun e => x (.inr e)) (by rw [Set.mem_ofPred_eq, hx']; exact h)) (not_le.2 ?_)
  rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hε, dist_pi_lt_iff hε]
  refine ⟨fun v => ?_, fun e => ?_⟩
  · have := hx (.inl v) (Set.mem_univ _)
    rw [Real.dist_eq, abs_lt]
    simp only [Sum.elim_inl, Set.mem_Ioo] at this
    constructor <;> linarith
  · have := hx (.inr e) (Set.mem_univ _)
    rw [Real.dist_eq, abs_lt]
    simp only [Sum.elim_inr, Set.mem_Ioo] at this
    constructor <;> linarith

end IsoDos.Multigraph
