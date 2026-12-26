import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Injectivity is stable under small perturbations
-/

namespace IsoDos

theorem exists_perturb {U W : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] [AddCommGroup W] [Module ℝ W]
    (F₀ F₁ : U →ₗ[ℝ] W) (h : ∀ u, F₀ u = 0 → u = 0) (c : ℝ) : ∃ B : ℝ, B ≠ 0 ∧ B ≠ c ∧ ∀ u, F₀ u + B⁻¹ • F₁ u = 0 → u = 0 := by
  obtain ⟨L, hL⟩ := F₀.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h)
  set N : Module.End ℝ U := L.comp F₁
  have hfin : ({μ | N.HasEigenvalue μ} ∪ {0, -c}).Finite := N.finite_hasEigenvalue.union (Set.toFinite _)
  obtain ⟨μ, -, hμ⟩ := Set.infinite_univ.exists_notMem_finite hfin
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hμ
  refine ⟨-μ, neg_ne_zero.2 hμ.2.1, fun h1 => hμ.2.2 (by rw [← h1, neg_neg]), fun u hu => ?_⟩
  by_contra hne
  refine hμ.1 (Module.End.hasEigenvalue_of_hasEigenvector (x := u) ⟨Module.End.mem_eigenspace_iff.2 ?_, hne⟩)
  have h1 := congrArg L hu
  rw [map_add, map_smul, map_zero] at h1
  have h2 : L (F₀ u) = u := LinearMap.congr_fun hL u
  have h3 : N u = L (F₁ u) := rfl
  rw [h2, ← h3] at h1
  have h4 : u = μ⁻¹ • N u := by
    rw [inv_neg, neg_smul] at h1
    exact (sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact h1))
  conv_rhs => rw [h4]
  rw [smul_smul, mul_inv_cancel₀ hμ.2.1, one_smul]

end IsoDos
