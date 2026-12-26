import IsoDos.Resolvent
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Basic.Real.Basic

/-!
# The first traces determine the characteristic polynomial
-/

open Finset PowerSeries

namespace IsoDos

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem derivation_prod {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [DecidableEq ι] (D : Derivation R S S) (s : Finset ι) (f : ι → S) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, D.leibniz, ih, sum_insert hi, erase_insert hi, smul_eq_mul, smul_eq_mul, mul_sum, add_comm]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [erase_insert_of_ne (fun h => hi (by rw [h]; exact hj)), prod_insert (fun h => hi (mem_of_mem_erase h))]
    ring

/-- **Jacobi's formula** for the derivative of a determinant. -/
theorem derivation_det {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (D : Derivation R S S) (M : Matrix n n S) :
    D M.det = Matrix.trace (M.adjugate * M.map D) := by
  have h1 : ∀ i, (M.adjugate * M.map D) i i = (M.updateCol i fun j => D (M j i)).det := fun i => by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]; rfl
  simp only [Matrix.trace, Matrix.diag_apply, h1, Matrix.det_apply]
  rw [map_sum, sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [← smul_sum]
  have h2 : D (Equiv.Perm.sign σ • ∏ i, M (σ i) i) = Equiv.Perm.sign σ • D (∏ i, M (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [h2, derivation_prod]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_prod_erase _ _ (mem_univ i), Matrix.updateCol_self, mul_comm]
  congr 1
  exact prod_congr rfl fun j hj => (Matrix.updateCol_ne (ne_of_mem_erase hj)).symm

theorem adjugate_one_sub (H : Matrix n n ℝ) : (one_sub H).adjugate = (one_sub H).det • res H := eq_smul_res (Matrix.mul_adjugate _)

theorem deriv_det_one_sub (H : Matrix n n ℝ) : d⁄dX (one_sub H).det = -((one_sub H).det * Matrix.trace (res H * H.map C)) := by
  have h1 : (one_sub H).map ⇑(derivative : Derivation ℝ ℝ⟦X⟧ ℝ⟦X⟧) = -H.map C := by
    ext1 i j
    simp only [one_sub, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, Derivation.leibniz, derivative_C, derivative_X,
      Matrix.neg_apply, mul_zero, zero_add, mul_one]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [derivation_det, h1, adjugate_one_sub, Matrix.mul_neg, Matrix.trace_neg, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem constantCoeff_det_one_sub (H : Matrix n n ℝ) : constantCoeff (one_sub H).det = 1 := by
  rw [RingHom.map_det]
  convert Matrix.det_one (R := ℝ) (n := n)
  ext i j
  by_cases h : i = j <;> simp [one_sub, Matrix.one_apply, h]

theorem det_one_sub_eq (H : Matrix n n ℝ) : (one_sub H).det = (H.charpolyRev : ℝ⟦X⟧) := by
  rw [Matrix.charpolyRev, ← Polynomial.coeToPowerSeries.ringHom_apply, RingHom.map_det]
  congr 1
  ext1 i j
  by_cases h : i = j <;> simp [one_sub, h] <;> exact mul_comm _ _

theorem coeff_det_one_sub {H : Matrix n n ℝ} {k : ℕ} (hk : Fintype.card n < k) : coeff k (one_sub H).det = 0 := by
  rw [det_one_sub_eq, Polynomial.coeff_coe, ← Matrix.reverse_charpoly]
  refine Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (Polynomial.reverse_natDegree_le _) ?_)
  rwa [Matrix.charpoly_natDegree_eq_dim]

/-- **Newton.** The traces of the first `card n` powers determine the determinant of `1 - X * H`. -/
theorem det_one_sub_congr {H H' : Matrix n n ℝ} (h : ∀ k < Fintype.card n, Matrix.trace (H ^ (k + 1)) = Matrix.trace (H' ^ (k + 1))) :
    (one_sub H).det = (one_sub H').det := by
  have key : ∀ (H : Matrix n n ℝ) (k : ℕ), coeff (k + 1) (one_sub H).det * (k + 1) =
      -∑ p ∈ antidiagonal k, coeff p.1 (one_sub H).det * Matrix.trace (H ^ (p.2 + 1)) := fun H k => by
    rw [← coeff_derivative, deriv_det_one_sub, map_neg, coeff_mul]
    congr 1
    exact sum_congr rfl fun p _ => by rw [coeff_trace_res, pow_succ]
  ext k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, constantCoeff_det_one_sub, constantCoeff_det_one_sub]
    | succ k =>
      by_cases hk : k < Fintype.card n
      · have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
        refine mul_right_cancel₀ h1 ?_
        rw [key, key]
        congr 1
        refine sum_congr rfl fun p hp => ?_
        have := mem_antidiagonal.1 hp
        rw [ih p.1 (by omega), h p.2 (by omega)]
      · rw [coeff_det_one_sub (by omega), coeff_det_one_sub (by omega)]

/-- The determinant of `1 - X * H` determines the traces of all powers. -/
theorem trace_pow_of_det {H H' : Matrix n n ℝ} (h1 : (one_sub H).det = (one_sub H').det) (k : ℕ) : Matrix.trace (H ^ k) = Matrix.trace (H' ^ k) := by
  cases k with
  | zero => simp
  | succ k =>
    have h2 := deriv_det_one_sub H
    rw [h1, deriv_det_one_sub H', neg_inj] at h2
    have h3 : (one_sub H').det ≠ 0 := fun h0 => by
      have := constantCoeff_det_one_sub H'
      rw [h0, map_zero] at this; exact zero_ne_one this
    have h4 := congrArg (coeff k) (mul_left_cancel₀ h3 h2)
    rw [coeff_trace_res, coeff_trace_res, ← pow_succ, ← pow_succ] at h4
    exact h4.symm

/-- The traces of all powers are determined by the first ones. -/
theorem trace_pow_congr {H H' : Matrix n n ℝ} (h : ∀ k < Fintype.card n, Matrix.trace (H ^ (k + 1)) = Matrix.trace (H' ^ (k + 1))) (k : ℕ) :
    Matrix.trace (H ^ k) = Matrix.trace (H' ^ k) := trace_pow_of_det (det_one_sub_congr h) k

open Polynomial in
theorem eval_charpolyRev_inv (H : Matrix n n ℝ) {t : ℝ} (ht : t ≠ 0) : H.charpolyRev.eval t⁻¹ * t ^ Fintype.card n = H.charpoly.eval t := by
  let _ : Invertible t := invertibleOfNonzero ht
  have h1 := eval₂_reverse_mul_pow (RingHom.id ℝ) t H.charpoly
  rw [Matrix.reverse_charpoly, Matrix.charpoly_natDegree_eq_dim, invOf_eq_inv] at h1
  exact h1

theorem charpoly_congr {H H' : Matrix n n ℝ} (h : H.charpolyRev = H'.charpolyRev) : H.charpoly = H'.charpoly := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ioi_infinite (0 : ℝ)).mono fun t ht => ?_)
  have h1 : t ≠ 0 := ne_of_gt ht
  rw [Set.mem_ofPred_eq, ← eval_charpolyRev_inv _ h1, ← eval_charpolyRev_inv _ h1, h]

theorem charpolyRev_of_det {H H' : Matrix n n ℝ} (h : (one_sub H).det = (one_sub H').det) : H.charpolyRev = H'.charpolyRev :=
  Polynomial.coe_injective ℝ (by rw [← det_one_sub_eq, h, det_one_sub_eq])

/-- Two matrices have the same characteristic polynomial if and only if the traces of all powers agree. -/
theorem charpoly_eq_iff {H H' : Matrix n n ℝ} : H.charpoly = H'.charpoly ↔ ∀ k, Matrix.trace (H ^ k) = Matrix.trace (H' ^ k) := by
  constructor
  · intro h
    refine trace_pow_of_det ?_
    rw [det_one_sub_eq, det_one_sub_eq, ← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, h]
  · exact fun h => charpoly_congr (charpolyRev_of_det (det_one_sub_congr fun k _ => h (k + 1)))

end IsoDos
