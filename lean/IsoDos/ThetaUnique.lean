import IsoDos.Arm
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The reduced equations have only one solution
-/

open Finset PowerSeries

namespace IsoDos

local notation "𝓢" => PowerSeries ℝ

theorem eq_zero_of_forall_X_pow_dvd {f : 𝓢} (h : ∀ n, X ^ n ∣ f) : f = 0 := by
  ext n
  exact X_pow_dvd_iff.1 (h (n + 1)) n (Nat.lt_succ_self n)

theorem dvd_of_dvd_mul_unit {f u : 𝓢} (hu : constantCoeff u ≠ 0) {n : ℕ} (h : X ^ n ∣ f * u) : X ^ n ∣ f := by
  have h1 : f = f * u * u⁻¹ := by rw [mul_assoc, PowerSeries.mul_inv_cancel u hu, mul_one]
  rw [h1]; exact h.mul_right _

variable {ι : Type*} [Fintype ι]

/-- The reduced system: `P` is the product of the values at the two hubs, `D` the product of the two reduced diagonal entries. -/
theorem reduced_unique {P P' D : 𝓢} {h h' p W : ι → 𝓢} (hD : constantCoeff D ≠ 0) (hp : ∀ i, constantCoeff (p i) ≠ 0)
    (hh : ∀ i, constantCoeff (h i) = 0) (hh' : ∀ i, constantCoeff (h' i) = 0)
    (h1 : P * D = (1 + ∑ i, h i) ^ 2) (h1' : P' * D = (1 + ∑ i, h' i) ^ 2)
    (h2 : ∀ i, h i * (1 + h i) * p i = X * W i * P) (h2' : ∀ i, h' i * (1 + h' i) * p i = X * W i * P') : (∀ i, h i = h' i) ∧ P = P' := by
  have key : ∀ n, ∀ i, X ^ n ∣ h i - h' i := by
    intro n
    induction n with
    | zero => intro i; simp
    | succ n ih =>
      intro i
      have h3 : X ^ n ∣ ∑ i, h i - ∑ i, h' i := by rw [← sum_sub_distrib]; exact dvd_sum fun i _ => ih i
      have h4 : X ^ n ∣ (P - P') * D := by
        rw [show (P - P') * D = (∑ i, h i - ∑ i, h' i) * (2 + ∑ i, h i + ∑ i, h' i) by linear_combination h1 - h1']
        exact h3.mul_right _
      have h5 := dvd_of_dvd_mul_unit hD h4
      have h6 : X ^ (n + 1) ∣ (h i - h' i) * ((1 + h i + h' i) * p i) := by
        rw [show (h i - h' i) * ((1 + h i + h' i) * p i) = X * (P - P') * W i by linear_combination h2 i - h2' i, pow_succ']
        exact (mul_dvd_mul_left X h5).mul_right _
      exact dvd_of_dvd_mul_unit (by simp [hh i, hh' i, hp i]) h6
  have h7 : ∀ i, h i = h' i := fun i => sub_eq_zero.1 (eq_zero_of_forall_X_pow_dvd fun n => key n i)
  refine ⟨h7, ?_⟩
  have h8 : (P - P') * D = 0 := by
    have : ∑ i, h i = ∑ i, h' i := sum_congr rfl fun i _ => h7 i
    rw [this] at h1; linear_combination h1 - h1'
  exact sub_eq_zero.1 ((mul_eq_zero.1 h8).resolve_right fun h => hD (by rw [h, map_zero]))

end IsoDos
