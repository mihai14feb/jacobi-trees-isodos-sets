import IsoDos.Signs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Fibres of smooth maps, and the derivative of the traces of the powers
-/

open Module
open scoped ContDiff

namespace IsoDos

/-- Near the point `θ` the set `S` is a smooth submanifold of dimension `d`: there is a smooth chart with smooth inverse that maps a neighborhood of
`θ` to an open subset of `ℝ ^ m × ℝ ^ d` and that maps `S` to the points whose first component is the first component of the image of `θ`. -/
def IsSubmanifoldAt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (S : Set W) (θ : W) (d : ℕ) : Prop :=
  ∃ (m : ℕ) (Ψ : OpenPartialHomeomorph W ((Fin m → ℝ) × (Fin d → ℝ))), θ ∈ Ψ.source ∧ ContDiffOn ℝ ∞ Ψ Ψ.source ∧
    ContDiffOn ℝ ∞ Ψ.symm Ψ.target ∧ ∀ θ' ∈ Ψ.source, θ' ∈ S ↔ (Ψ θ').1 = (Ψ θ).1

/-- The implicit function theorem. -/
theorem isSubmanifoldAt_of_fibre {W ι : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [Fintype ι] {Φ : W → ι → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) {θ : W} {D : W →L[ℝ] (ι → ℝ)} (hD : HasFDerivAt Φ D θ) {d : ℕ} (h1 : finrank ℝ (LinearMap.ker (D : W →ₗ[ℝ] ι → ℝ)) ≤ d)
    (h2 : Fintype.card ι + d = finrank ℝ W) {U : Set W} (hU : IsOpen U) (hθ : θ ∈ U) {S : Set W} (hS : ∀ θ' ∈ U, θ' ∈ S ↔ Φ θ' = Φ θ) :
    IsSubmanifoldAt S θ d := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have h3 := (D : W →ₗ[ℝ] ι → ℝ).finrank_range_add_finrank_ker
  have h4 : finrank ℝ (LinearMap.range (D : W →ₗ[ℝ] ι → ℝ)) ≤ Fintype.card ι := (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℝ).le
  have h5 : finrank ℝ (LinearMap.ker (D : W →ₗ[ℝ] ι → ℝ)) = d := by omega
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.ker (D : W →ₗ[ℝ] ι → ℝ)).subtype (Submodule.ker_subtype _)
  let e₁ : (ι → ℝ) ≃L[ℝ] (Fin (Fintype.card ι) → ℝ) := (LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin ι).symm).toContinuousLinearEquiv
  let e₂ : LinearMap.ker (D : W →ₗ[ℝ] ι → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := (finBasisOfFinrankEq ℝ _ h5).equivFun
  let L : W →L[ℝ] (Fin d → ℝ) := LinearMap.toContinuousLinearMap ((e₂ : _ →ₗ[ℝ] (Fin d → ℝ)).comp g)
  let A : W →L[ℝ] (Fin (Fintype.card ι) → ℝ) × (Fin d → ℝ) := ((e₁ : (ι → ℝ) →L[ℝ] _).comp D).prod L
  have hA : Function.Injective (A : W →ₗ[ℝ] (Fin (Fintype.card ι) → ℝ) × (Fin d → ℝ)) := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun u hu => ?_)
    have h6 : e₁ (D u) = 0 := congrArg Prod.fst hu
    have h7 : e₂ (g u) = 0 := congrArg Prod.snd hu
    have h8 : D u = 0 := (map_eq_zero_iff _ e₁.injective).1 h6
    have h9 : g u = 0 := (map_eq_zero_iff _ e₂.injective).1 h7
    have h10 : g u = ⟨u, h8⟩ := LinearMap.congr_fun hg ⟨u, h8⟩
    rw [h10] at h9
    exact congrArg Subtype.val h9
  have hdim : finrank ℝ W = finrank ℝ ((Fin (Fintype.card ι) → ℝ) × (Fin d → ℝ)) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun, h2]
  let Ae : W ≃L[ℝ] (Fin (Fintype.card ι) → ℝ) × (Fin d → ℝ) := (LinearMap.linearEquivOfInjective (A : W →ₗ[ℝ] (Fin (Fintype.card ι) → ℝ) × (Fin d → ℝ)) hA hdim).toContinuousLinearEquiv
  have hAe : (Ae : W →L[ℝ] _) = A := by ext1 u; rfl
  let F : W → (Fin (Fintype.card ι) → ℝ) × (Fin d → ℝ) := fun θ' => (e₁ (Φ θ'), L θ')
  have hF : ContDiff ℝ ∞ F := (e₁.contDiff.comp hΦ).prodMk L.contDiff
  have hF' : HasFDerivAt F (Ae : W →L[ℝ] _) θ := by
    rw [hAe]; exact (e₁.hasFDerivAt.comp θ hD).prodMk L.hasFDerivAt
  let O : Set W := U ∩ fderiv ℝ F ⁻¹' Set.range ((↑) : (W ≃L[ℝ] (Fin (Fintype.card ι) → ℝ) × (Fin d → ℝ)) → W →L[ℝ] _)
  have hO : IsOpen O := hU.inter ((ContinuousLinearEquiv.isOpen).preimage (hF.continuous_fderiv (by simp)))
  have hθO : θ ∈ O := ⟨hθ, Ae, hF'.fderiv.symm⟩
  let Ψ := (hF.contDiffAt.toOpenPartialHomeomorph F hF' (by simp)).restrOpen O hO
  have hs : Ψ.source ⊆ O := fun u hu => hu.2
  refine ⟨Fintype.card ι, Ψ, ⟨hF.contDiffAt.mem_toOpenPartialHomeomorph_source hF' (by simp), hθO⟩, hF.contDiffOn, fun y hy => ?_, fun θ' hθ' => ?_⟩
  · obtain ⟨B, hB⟩ := (hs (Ψ.map_target hy)).2
    refine (Ψ.contDiffAt_symm (f₀' := B) hy ?_ hF.contDiffAt).contDiffWithinAt
    rw [hB]
    exact (hF.differentiable (by simp)).differentiableAt.hasFDerivAt
  · rw [hS θ' (hs hθ').1]
    exact (e₁.injective.eq_iff).symm

section trace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The derivative of the powers of a matrix, up to conjugation under the trace. -/
theorem hasDerivAt_pow_aux {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ} {t : ℝ} (h : ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) t) (k : ℕ) :
    ∃ Q : Matrix n n ℝ, (∀ i j, HasDerivAt (fun t => (A t ^ k) i j) (Q i j) t) ∧ ∀ m, Matrix.trace (Q * A t ^ (m + 1)) = k * Matrix.trace (A t ^ (k + m) * A') := by
  induction k with
  | zero => exact ⟨0, fun i j => by simpa using hasDerivAt_const t _, fun m => by simp⟩
  | succ k ih =>
    obtain ⟨Q, h1, h2⟩ := ih
    refine ⟨Q * A t + A t ^ k * A', fun i j => ?_, fun m => ?_⟩
    · simp only [pow_succ, Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
      exact HasDerivAt.fun_sum fun l _ => (h1 i l).mul (h l j)
    · have h3 : Matrix.trace (A t ^ k * A' * A t ^ (m + 1)) = Matrix.trace (A t ^ (k + 1 + m) * A') := by
        rw [Matrix.trace_mul_comm, ← mul_assoc, ← pow_add]; congr 3; omega
      rw [add_mul, Matrix.trace_add, h3, mul_assoc, ← pow_succ', h2, show k + (m + 1) = k + 1 + m by omega]
      push_cast; ring

/-- The derivative of the trace of a power. -/
theorem hasDerivAt_trace_pow {A : ℝ → Matrix n n ℝ} {A' : Matrix n n ℝ} {t : ℝ} (h : ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) t) (k : ℕ) :
    HasDerivAt (fun t => Matrix.trace (A t ^ (k + 1))) ((k + 1) * Matrix.trace (A t ^ k * A')) t := by
  obtain ⟨Q, h1, h2⟩ := hasDerivAt_pow_aux h k
  have h3 : ((k : ℝ) + 1) * Matrix.trace (A t ^ k * A') = Matrix.trace (Q * A t + A t ^ k * A') := by
    have := h2 0
    rw [zero_add, pow_one, add_zero] at this
    rw [Matrix.trace_add, this]; ring
  rw [h3]
  simp only [Matrix.trace, Matrix.diag_apply, pow_succ, Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun l _ => (h1 i l).mul (h l i)

theorem contDiff_trace_pow {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {A : W → Matrix n n ℝ} (h : ∀ i j, ContDiff ℝ ∞ fun u => A u i j) (k : ℕ) :
    ContDiff ℝ ∞ fun u => Matrix.trace (A u ^ k) := by
  have h1 : ∀ i j, ContDiff ℝ ∞ fun u => (A u ^ k) i j := by
    induction k with
    | zero => intro i j; simpa using contDiff_const
    | succ k ih =>
      intro i j
      simp only [pow_succ, Matrix.mul_apply]
      exact ContDiff.sum fun l _ => (ih i l).mul (h l j)
  exact ContDiff.sum fun i _ => h1 i i

end trace

end IsoDos
