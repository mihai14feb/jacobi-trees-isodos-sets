import IsoDos.Series
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The trace of the Green's function as a logarithmic derivative

Write `g v = X * u v`. For the solutions of the equations of the Green's functions the sum of the `u v` is determined by the quotient
`∏ (1 + f e) / ∏ u v`, because it is a logarithmic derivative.
-/

open Finset PowerSeries

namespace IsoDos

/-- The logarithmic Euler derivative of a power series. -/
noncomputable def ld (u : ℝ⟦X⟧) : ℝ⟦X⟧ := X * d⁄dX u * u⁻¹

theorem isUnit_of_coeff {u : ℝ⟦X⟧} (hu : constantCoeff u ≠ 0) : u * u⁻¹ = 1 := PowerSeries.mul_inv_cancel u hu

theorem ld_mul {u v : ℝ⟦X⟧} (hu : constantCoeff u ≠ 0) (hv : constantCoeff v ≠ 0) : ld (u * v) = ld u + ld v := by
  have h1 := isUnit_of_coeff hu
  have h2 := isUnit_of_coeff hv
  simp only [ld, PowerSeries.mul_inv_rev, Derivation.leibniz, smul_eq_mul]
  linear_combination (X * d⁄dX v * v⁻¹) * h1 + (X * d⁄dX u * u⁻¹) * h2

theorem ld_prod {ι : Type*} (s : Finset ι) (u : ι → ℝ⟦X⟧) (hu : ∀ i ∈ s, constantCoeff (u i) ≠ 0) : ld (∏ i ∈ s, u i) = ∑ i ∈ s, ld (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ld]
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, ld_mul (hu i (mem_insert_self _ _)), ih fun j hj => hu j (mem_insert_of_mem hj)]
    rw [map_prod]
    exact prod_ne_zero_iff.2 fun j hj => hu j (mem_insert_of_mem hj)

namespace Multigraph

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] (G : Multigraph V E)

omit [Fintype V] in
/-- The sum of `f` over the darts that start at `v`. -/
theorem sum_star (f : E → ℝ⟦X⟧) (φ : V → ℝ⟦X⟧) [Fintype V] :
    ∑ v, φ v * ∑ e, ((if G.fst e = v then f e else 0) + if G.snd e = v then f e else 0) = ∑ e, f e * (φ (G.fst e) + φ (G.snd e)) := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  ring

/-- **The trace formula.** -/
theorem trace_formula {b : V → ℝ} {w : E → ℝ} {u : V → ℝ⟦X⟧} {f : E → ℝ⟦X⟧} (hu : ∀ v, constantCoeff (u v) = 1)
    (hf : ∀ e, constantCoeff (f e) = 0)
    (h1 : ∀ v, u v * (1 - X * C (b v)) = 1 + ∑ e, ((if G.fst e = v then f e else 0) + if G.snd e = v then f e else 0))
    (h2 : ∀ e, f e * (1 + f e) = C (w e) * (X * u (G.fst e)) * (X * u (G.snd e))) :
    ∑ v, u v = Fintype.card V + ld (∏ v, u v) - ld (∏ e, (1 + f e)) := by
  have hu' : ∀ v, constantCoeff (u v) ≠ 0 := fun v => by rw [hu]; exact one_ne_zero
  have hf' : ∀ e, constantCoeff (1 + f e) ≠ 0 := fun e => by rw [map_add, hf, map_one, add_zero]; exact one_ne_zero
  rw [ld_prod _ _ fun v _ => hu' v, ld_prod _ _ fun e _ => hf' e]
  -- the derivative of the vertex equations
  have h3 : ∀ v, u v = 1 + ∑ e, ((if G.fst e = v then f e else 0) + if G.snd e = v then f e else 0) + ld (u v) *
      (1 + ∑ e, ((if G.fst e = v then f e else 0) + if G.snd e = v then f e else 0)) -
      ∑ e, ((if G.fst e = v then X * d⁄dX (f e) else 0) + if G.snd e = v then X * d⁄dX (f e) else 0) := fun v => by
    have h4 := congrArg (fun x => X * d⁄dX x) (h1 v)
    have h0 : X * d⁄dX (∑ e, ((if G.fst e = v then f e else 0) + if G.snd e = v then f e else 0)) =
        ∑ e, ((if G.fst e = v then X * d⁄dX (f e) else 0) + if G.snd e = v then X * d⁄dX (f e) else 0) := by
      rw [map_sum, mul_sum]
      refine sum_congr rfl fun e _ => ?_
      split_ifs <;> simp [mul_add]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, derivative_C, derivative_X] at h4
    rw [map_add, Derivation.map_one_eq_zero, zero_add, h0] at h4
    have h5 := isUnit_of_coeff (hu' v)
    rw [← h1 v, ld]
    linear_combination -h4 - (X * d⁄dX (u v) * (1 - X * C (b v))) * h5
  -- the derivative of the edge equations
  have h6 : ∀ e, f e * (2 + ld (u (G.fst e)) + ld (u (G.snd e))) = X * d⁄dX (f e) + (X * d⁄dX (f e) - ld (1 + f e)) := fun e => by
    have h7 := isUnit_of_coeff (hf' e)
    have h8 := isUnit_of_coeff (hu' (G.fst e))
    have h9 := isUnit_of_coeff (hu' (G.snd e))
    have h10 := congrArg (fun x => X * d⁄dX x) (h2 e)
    simp only [Derivation.leibniz, map_add, Derivation.map_one_eq_zero, smul_eq_mul, derivative_C, derivative_X, zero_add, mul_zero, mul_one,
      add_zero] at h10
    simp only [ld, map_add, Derivation.map_one_eq_zero, zero_add]
    have h11 := h2 e
    have h12 : f e * (2 + X * d⁄dX (u (G.fst e)) * (u (G.fst e))⁻¹ + X * d⁄dX (u (G.snd e)) * (u (G.snd e))⁻¹) * (1 + f e) =
        X * d⁄dX (f e) * (1 + 2 * f e) := by
      linear_combination (2 + X * d⁄dX (u (G.fst e)) * (u (G.fst e))⁻¹ + X * d⁄dX (u (G.snd e)) * (u (G.snd e))⁻¹) * h11 - h10 +
        (C (w e) * X * X * u (G.snd e) * (X * d⁄dX (u (G.fst e)))) * h8 + (C (w e) * X * X * u (G.fst e) * (X * d⁄dX (u (G.snd e)))) * h9
    linear_combination (1 + f e)⁻¹ * h12 + (2 * X * d⁄dX (f e) - f e * (2 + X * d⁄dX (u (G.fst e)) * (u (G.fst e))⁻¹ +
      X * d⁄dX (u (G.snd e)) * (u (G.snd e))⁻¹)) * h7
  have h13 := G.sum_star f fun v => 1 + ld (u v)
  have h14 := G.sum_star (fun e => X * d⁄dX (f e)) fun _ => 1
  simp only [one_mul] at h14
  have h15 : ∑ v, u v = ∑ v, (1 + ld (u v)) + ∑ v, (1 + ld (u v)) * ∑ e, ((if G.fst e = v then f e else 0) + if G.snd e = v then f e else 0) -
      ∑ v, ∑ e, ((if G.fst e = v then X * d⁄dX (f e) else 0) + if G.snd e = v then X * d⁄dX (f e) else 0) := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    linear_combination h3 v
  rw [h15, h13, h14, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, add_sub_assoc, ← sum_sub_distrib]
  have h16 : ∑ e, (f e * (1 + ld (u (G.fst e)) + (1 + ld (u (G.snd e)))) - X * d⁄dX (f e) * (1 + 1)) = -∑ e, ld (1 + f e) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun e _ => ?_
    linear_combination h6 e
  rw [h16]; ring

end Multigraph

end IsoDos
