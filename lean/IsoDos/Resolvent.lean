import IsoDos.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Polynomial

/-!
# The generating function of the powers of a matrix, and adjugates of singular symmetric matrices
-/

open Finset PowerSeries

namespace IsoDos

section res

variable {n S : Type*} [Fintype n] [DecidableEq n] [CommRing S]

/-- The matrix of the power series `∑ N ^ k * X ^ k`. -/
noncomputable def res (N : Matrix n n S) : Matrix n n S⟦X⟧ := Matrix.of fun i j => PowerSeries.mk fun k => (N ^ k) i j

theorem coeff_res (N : Matrix n n S) (i j : n) (k : ℕ) : coeff k (res N i j) = (N ^ k) i j := by simp [res]

/-- `1 - X * N`. -/
noncomputable def one_sub (N : Matrix n n S) : Matrix n n S⟦X⟧ := 1 - (X : S⟦X⟧) • N.map C

theorem res_eq (N : Matrix n n S) : res N = 1 + (X : S⟦X⟧) • (N.map C * res N) := by
  ext i j k
  rw [coeff_res, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add]
  cases k with
  | zero =>
    simp only [pow_zero, coeff_zero_X_mul, add_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ k =>
    have h1 : coeff (k + 1) ((1 : Matrix n n S⟦X⟧) i j) = 0 := by
      rw [Matrix.one_apply]; split_ifs <;> simp [coeff_one]
    rw [h1, zero_add, coeff_succ_X_mul, Matrix.mul_apply, map_sum, pow_succ', Matrix.mul_apply]
    exact sum_congr rfl fun l _ => by rw [Matrix.map_apply, coeff_C_mul, coeff_res]

theorem res_eq' (N : Matrix n n S) : res N = 1 + (X : S⟦X⟧) • (res N * N.map C) := by
  ext i j k
  rw [coeff_res, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add]
  cases k with
  | zero =>
    simp only [pow_zero, coeff_zero_X_mul, add_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ k =>
    have h1 : coeff (k + 1) ((1 : Matrix n n S⟦X⟧) i j) = 0 := by
      rw [Matrix.one_apply]; split_ifs <;> simp [coeff_one]
    rw [h1, zero_add, coeff_succ_X_mul, Matrix.mul_apply, map_sum, pow_succ, Matrix.mul_apply]
    exact sum_congr rfl fun l _ => by rw [Matrix.map_apply, coeff_mul_C, coeff_res]

theorem res_mul_one_sub (N : Matrix n n S) : res N * one_sub N = 1 := by
  rw [one_sub, mul_sub, mul_one, Matrix.mul_smul]
  conv_lhs => lhs; rw [res_eq']
  rw [add_sub_cancel_right]

theorem one_sub_mul_res (N : Matrix n n S) : one_sub N * res N = 1 := by
  rw [one_sub, sub_mul, one_mul, Matrix.smul_mul]
  conv_lhs => lhs; rw [res_eq]
  rw [add_sub_cancel_right]

theorem coeff_trace_res (N K : Matrix n n S) (k : ℕ) : coeff k (Matrix.trace (res N * K.map C)) = Matrix.trace (N ^ k * K) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, map_sum, Matrix.map_apply, coeff_mul_C, coeff_res]

theorem trace_res_eq_zero {N K : Matrix n n S} (h : ∀ k, Matrix.trace (N ^ k * K) = 0) : Matrix.trace (res N * K.map C) = 0 := by
  ext k; rw [coeff_trace_res, h, map_zero]

theorem res_symm {N : Matrix n n S} (hN : N.transpose = N) (i j : n) : res N i j = res N j i := by
  ext k
  rw [coeff_res, coeff_res, ← Matrix.transpose_apply (N ^ k), Matrix.transpose_pow, hN]

/-- A multiple of the resolvent. -/
theorem eq_smul_res {N : Matrix n n S} {A : Matrix n n S⟦X⟧} {q : S⟦X⟧} (h : one_sub N * A = q • (1 : Matrix n n S⟦X⟧)) : A = q • res N := by
  have := congrArg (res N * ·) h
  simpa only [← mul_assoc, res_mul_one_sub, one_mul, Matrix.mul_smul, mul_one] using this

end res

section adjugate

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

theorem adjugate_kernel {M : Matrix n n K} {u : n → K} (hu : M.mulVec u = 0) {i₀ : n} (h0 : u i₀ ≠ 0) (i j k : n) :
    u i * M.adjugate j k = u j * M.adjugate i k := by
  have hr : ∀ l, ∑ m, M l m * u m = 0 := fun l => congrFun hu l
  have key : (M.updateRow k (u i • Pi.single j 1 + (-u j) • Pi.single i 1)).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨u, fun h => h0 (congrFun h i₀), ?_⟩
    ext l
    change ∑ m, _ * u m = 0
    by_cases hl : l = k
    · subst hl
      simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
      simp [Pi.single_apply]; ring
    · simp only [Matrix.updateRow_ne hl]; exact hr l
  rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul, ← Matrix.adjugate_apply, ← Matrix.adjugate_apply] at key
  linear_combination key

/-- If a symmetric matrix kills `u`, its adjugate is a multiple of `u uᵀ`. -/
theorem trace_adjugate_mul {M Δ : Matrix n n K} (hM : M.transpose = M) {u : n → K} (hu : M.mulVec u = 0) {i₀ : n} (h0 : u i₀ ≠ 0)
    (hΔ : ∑ i, ∑ j, Δ i j * (u i * u j) = 0) : Matrix.trace (M.adjugate * Δ) = 0 := by
  have hs : ∀ i j, M.adjugate i j = M.adjugate j i := fun i j => by
    rw [← Matrix.transpose_apply M.adjugate, Matrix.adjugate_transpose, hM]
  have h1 : ∀ i j, u i₀ ^ 2 * M.adjugate i j = M.adjugate i₀ i₀ * (u i * u j) := fun i j => by
    have h2 := adjugate_kernel hu h0 i₀ i j
    have h3 := adjugate_kernel hu h0 i₀ j i₀
    rw [hs i₀ j] at h2
    linear_combination u i₀ * h2 + u i * h3
  have h4 : u i₀ ^ 2 * Matrix.trace (M.adjugate * Δ) = M.adjugate i₀ i₀ * ∑ i, ∑ j, Δ i j * (u i * u j) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    linear_combination Δ i j * h1 j i
  rw [hΔ, mul_zero] at h4
  exact (mul_eq_zero.1 h4).resolve_left (pow_ne_zero _ h0)

end adjugate

section degree

variable {n S : Type*} [Fintype n] [DecidableEq n] [CommRing S]

open Polynomial in
/-- The adjugate of `1 - X * H` has degree less than the size. -/
theorem coeff_adjugate_eq_zero (H : Matrix n n S) (i j : n) {k : ℕ} (hk : Fintype.card n ≤ k) :
    ((1 - (Polynomial.X : S[X]) • H.map Polynomial.C).adjugate i j).coeff k = 0 := by
  have h1 : (1 - (Polynomial.X : S[X]) • H.map Polynomial.C).updateRow j (Pi.single i 1) =
      (Polynomial.X : S[X]) • ((-H).updateRow j 0).map Polynomial.C + ((1 : Matrix n n S).updateRow j (Pi.single i 1)).map Polynomial.C := by
    ext a c : 2
    by_cases ha : a = j
    · subst ha
      simp only [Matrix.updateRow_self, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Pi.zero_apply, map_zero, smul_zero, zero_add,
        Pi.single_apply]
      split_ifs <;> simp
    · simp only [Matrix.updateRow_ne ha, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.neg_apply, map_neg,
        Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp <;> ring
  rw [Matrix.adjugate_apply, h1]
  rcases hk.eq_or_lt with rfl | hk
  · rw [Polynomial.coeff_det_X_add_C_card]
    exact Matrix.det_eq_zero_of_row_eq_zero j fun c => by simp
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_det_X_add_C_le _ _).trans_lt hk)

end degree

end IsoDos
