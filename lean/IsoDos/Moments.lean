import IsoDos.Main
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-!
# The density of states is determined by its moments

The operators are bounded, so by the Weierstrass theorem two parameters have the same density of states if and only if all moments agree.
-/

open Finset
open scoped InnerProductSpace

namespace IsoDos

section Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem specInt_near {T : H →L[ℂ] H} (δ : H) {R ε : ℝ} (hR : ‖T‖ ≤ R) (hε : 0 ≤ ε) {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ x ∈ Set.Icc (-R) R, |g x - f x| ≤ ε) : |specInt T δ g - specInt T δ f| ≤ ε * ‖δ‖ ^ 2 := by
  have h1 : specInt T δ g - specInt T δ f = RCLike.re ⟪δ, cfc (fun x => g x - f x) T δ⟫_ℂ := by
    rw [cfc_sub (R := ℝ) (a := T) g f hg.continuousOn hf.continuousOn, specInt, specInt, ← map_sub, ← inner_sub_right]; rfl
  have h2 : ‖cfc (fun x => g x - f x) T‖ ≤ ε := norm_cfc_le hε fun x hx => by
    refine h x ?_
    have h3 : ‖x‖ ≤ ‖T‖ := by
      have := spectrum.norm_le_norm_mul_of_mem hx
      refine this.trans ?_
      calc ‖T‖ * ‖(1 : H →L[ℂ] H)‖ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)
        _ = ‖T‖ := mul_one _
    rw [Real.norm_eq_abs] at h3
    exact abs_le.1 (h3.trans hR)
  rw [h1]
  calc |RCLike.re ⟪δ, cfc (fun x => g x - f x) T δ⟫_ℂ| ≤ ‖⟪δ, cfc (fun x => g x - f x) T δ⟫_ℂ‖ := RCLike.abs_re_le_norm _
    _ ≤ ‖δ‖ * ‖cfc (fun x => g x - f x) T δ‖ := norm_inner_le_norm _ _
    _ ≤ ‖δ‖ * (ε * ‖δ‖) := mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)))
        (norm_nonneg _)
    _ = ε * ‖δ‖ ^ 2 := by ring

theorem specInt_polynomial {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (δ : H) (p : Polynomial ℝ) :
    specInt T δ (fun x => p.eval x) = p.sum fun k c => c * specInt T δ fun x => x ^ k := by
  have h1 : specInt T δ (fun x => p.eval x) = RCLike.re ⟪δ, Polynomial.aeval T p δ⟫_ℂ := by
    rw [specInt, cfc_polynomial (R := ℝ) p T hT]
  rw [h1, Polynomial.aeval_eq_sum_range, Polynomial.sum_over_range _ (fun _ => zero_mul _), _root_.sum_apply, inner_sum, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [specInt_pow hT, _root_.smul_apply, inner_smul_right_eq_smul, RCLike.smul_re]

end Spectral

namespace Multigraph

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Multigraph V E)

theorem dos_polynomial (b : V → ℝ) (a : E → ℝ) (p : Polynomial ℝ) :
    G.dos b a (fun x => p.eval x) = p.sum fun k c => c * G.dos b a fun x => x ^ k := by
  simp only [dos]
  rw [sum_congr rfl fun v _ => specInt_polynomial (G.jacobi_isSelfAdjoint v b a) _ p]
  simp only [Polynomial.sum_def]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum]; ring

theorem exists_dos_near (b : V → ℝ) (a : E → ℝ) : ∃ R C : ℝ, 0 ≤ C ∧ ∀ R' ≥ R, ∀ ε ≥ 0, ∀ f g : ℝ → ℝ, Continuous f → Continuous g →
    (∀ x ∈ Set.Icc (-R') R', |g x - f x| ≤ ε) → |G.dos b a g - G.dos b a f| ≤ ε * C := by
  refine ⟨∑ v, ‖G.jacobi v b a‖, (Fintype.card V : ℝ)⁻¹ * ∑ v, ‖G.rootVec v‖ ^ 2, by positivity, fun R' hR' ε hε f g hf hg h => ?_⟩
  rw [dos, dos, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card V : ℝ)⁻¹)]
  have h1 : |∑ v, (specInt (G.jacobi v b a) (G.rootVec v) g - specInt (G.jacobi v b a) (G.rootVec v) f)| ≤ ∑ v, ε * ‖G.rootVec v‖ ^ 2 :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => specInt_near _
      ((single_le_sum (f := fun v => ‖G.jacobi v b a‖) (fun _ _ => norm_nonneg _) (mem_univ v)).trans hR') hε hf hg h)
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
  rw [← mul_sum]; ring

/-- Two parameters have the same density of states if and only if all moments agree. -/
theorem dos_eq_iff [Nonempty V] (b b' : V → ℝ) (a a' : E → ℝ) : (∀ f : ℝ → ℝ, Continuous f → G.dos b' a' f = G.dos b a f) ↔
    ∀ k, ∑ v, G.walkMoment v b' (fun γ => a' γ.1) k = ∑ v, G.walkMoment v b (fun γ => a γ.1) k := by
  have hV : (Fintype.card V : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero)
  constructor
  · intro h k
    have := h (fun x => x ^ k) (continuous_pow k)
    rw [dos_pow, dos_pow] at this
    exact mul_left_cancel₀ hV this
  · intro h f hf
    have h1 : ∀ p : Polynomial ℝ, G.dos b' a' (fun x => p.eval x) = G.dos b a (fun x => p.eval x) := fun p => by
      rw [dos_polynomial, dos_polynomial]
      congr 1; funext k c; rw [dos_pow, dos_pow, h k]
    obtain ⟨R, C, hC, hR⟩ := G.exists_dos_near b a
    obtain ⟨R', C', hC', hR'⟩ := G.exists_dos_near b' a'
    refine eq_of_abs_sub_le_all fun ε hε => ?_
    have hε' : 0 < ε / (C + C' + 1) := by positivity
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-(max R R')) (max R R') f hf.continuousOn _ hε'
    have h2 := hR _ (le_max_left R R') _ hε'.le f (fun x => p.eval x) hf p.continuous fun x hx => (hp x hx).le
    have h3 := hR' _ (le_max_right R R') _ hε'.le f (fun x => p.eval x) hf p.continuous fun x hx => (hp x hx).le
    rw [h1 p] at h3
    have h4 : ε / (C + C' + 1) * C + ε / (C + C' + 1) * C' ≤ ε := by
      rw [← mul_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    rw [abs_le] at h2 h3 ⊢
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-- The IsoDOS set in terms of the moments. -/
theorem mem_isoDos_iff [Nonempty V] {θ θ' : (V → ℝ) × (E → ℝ)} : θ' ∈ G.isoDos θ ↔ (∀ e, 0 < θ'.2 e) ∧
    ∀ k, MvPolynomial.eval (Sum.elim θ'.1 fun e => θ'.2 e ^ 2) (G.mom k) = MvPolynomial.eval (Sum.elim θ.1 fun e => θ.2 e ^ 2) (G.mom k) := by
  simp only [eval_mom, isoDos, Set.mem_ofPred_eq, dos_eq_iff]

end Multigraph

end IsoDos
