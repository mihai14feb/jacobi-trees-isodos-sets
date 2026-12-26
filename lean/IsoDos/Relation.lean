import IsoDos.Series
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp

/-!
# The linear relation between the Green's functions

A derivation that kills all moments gives a linear relation between the functions `g v` and `f e`.
-/

open Finset PowerSeries

namespace IsoDos

section hatD

variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K] (D : Derivation k K K)

/-- A derivation applied to the coefficients. -/
noncomputable def cD (φ : K⟦X⟧) : K⟦X⟧ := PowerSeries.mk fun n => D (coeff n φ)

theorem coeff_cD (φ : K⟦X⟧) (n : ℕ) : coeff n (cD D φ) = D (coeff n φ) := by simp [cD]

theorem cD_add (φ ψ : K⟦X⟧) : cD D (φ + ψ) = cD D φ + cD D ψ := by ext n; simp [coeff_cD]

theorem cD_zero : cD D 0 = 0 := by ext n; simp [coeff_cD]

theorem cD_sum {ι : Type*} (A : Finset ι) (φ : ι → K⟦X⟧) : cD D (∑ i ∈ A, φ i) = ∑ i ∈ A, cD D (φ i) := by
  ext n; simp [coeff_cD]

theorem cD_C (r : K) : cD D (C r) = C (D r) := by
  ext n; rw [coeff_cD, coeff_C, coeff_C]; split_ifs <;> simp

theorem cD_X : cD D X = 0 := by
  ext n; rw [coeff_cD, coeff_X]; split_ifs <;> simp

theorem cD_one : cD D 1 = 0 := by
  have := cD_C D 1
  rwa [map_one, Derivation.map_one_eq_zero, map_zero] at this

theorem cD_mul (φ ψ : K⟦X⟧) : cD D (φ * ψ) = cD D φ * ψ + φ * cD D ψ := by
  ext n
  simp only [coeff_cD, coeff_mul, map_sum, map_add, Derivation.leibniz, smul_eq_mul, sum_add_distrib]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun p _ => mul_comm _ _

/-- The derivation `X ^ 2 * d / dX`. -/
noncomputable def dX (φ : K⟦X⟧) : K⟦X⟧ := X ^ 2 * derivative φ

theorem dX_add (φ ψ : K⟦X⟧) : dX (φ + ψ) = dX φ + dX ψ := by simp [dX, mul_add]
theorem dX_sum {ι : Type*} (A : Finset ι) (φ : ι → K⟦X⟧) : dX (∑ i ∈ A, φ i) = ∑ i ∈ A, dX (φ i) := by simp [dX, mul_sum]
theorem dX_C (r : K) : dX (C r) = 0 := by simp [dX]
theorem dX_X : dX (X : K⟦X⟧) = X ^ 2 := by simp [dX]
theorem dX_mul (φ ψ : K⟦X⟧) : dX (φ * ψ) = dX φ * ψ + φ * dX ψ := by
  simp only [dX, Derivation.leibniz, smul_eq_mul]; ring

end hatD

namespace Multigraph

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] (G : Multigraph V E)

/-- The sum over the darts that start at a vertex. -/
def star {S : Type*} [AddCommMonoid S] (f : E → S) (v : V) : S := ∑ e, ((if G.fst e = v then f e else 0) + if G.snd e = v then f e else 0)

theorem sum_star_mul {S : Type*} [CommRing S] (f : E → S) (φ : V → S) : ∑ v, G.star f v * φ v = ∑ e, f e * (φ (G.fst e) + φ (G.snd e)) := by
  simp only [star, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, mul_add]

omit [Fintype V] in
theorem map_star {S S' : Type*} [AddCommMonoid S] [AddCommMonoid S'] (φ : S → S') (h0 : φ 0 = 0) (ha : ∀ x y, φ (x + y) = φ x + φ y) (f : E → S) (v : V) :
    φ (G.star f v) = G.star (fun e => φ (f e)) v := by
  let ψ : S →+ S' := ⟨⟨φ, h0⟩, ha⟩
  change ψ _ = _
  simp only [star, map_sum, map_add, apply_ite ψ, map_zero]
  rfl

/-- **The linear relation.** -/
theorem relation {k K : Type*} [CommRing k] [Field K] [CharZero K] [Algebra k K] (D : Derivation k K K) {b : V → K} {w : E → K} (hw : ∀ e, w e ≠ 0)
    {g : V → K⟦X⟧} {f : E → K⟦X⟧} (hg0 : ∀ v, coeff 0 (g v) = 0) (hf0 : ∀ e, coeff 0 (f e) = 0)
    (h1 : ∀ v, g v * (1 - X * C (b v)) = X * (1 + G.star f v)) (h2 : ∀ e, f e * (1 + f e) = C (w e) * g (G.fst e) * g (G.snd e))
    (hD : ∀ n, D (∑ v, coeff n (g v)) = 0) : ∑ v, C (D (b v)) * g v + ∑ e, C (D (w e) / w e) * f e = 0 := by
  have hu : ∀ {φ : K⟦X⟧}, coeff 0 φ = 0 → 1 + φ ≠ 0 := fun {φ} hφ h => by
    have := congrArg (coeff 0) h
    rw [map_add, hφ] at this; simp at this
  have hg : ∀ v, g v ≠ 0 := fun v h => by
    have := h1 v
    rw [h, zero_mul] at this
    refine (mul_ne_zero X_ne_zero (hu ?_)) this.symm
    rw [star, map_sum]
    refine sum_eq_zero fun e _ => ?_
    rw [map_add, apply_ite (coeff 0), apply_ite (coeff 0), hf0, map_zero, ite_self, ite_self, add_zero]
  have hf : ∀ e, f e ≠ 0 := fun e h => by
    have := h2 e
    rw [h, zero_mul] at this
    exact mul_ne_zero (mul_ne_zero ((map_ne_zero_iff C (C_injective)).2 (hw e)) (hg _)) (hg _) this.symm
  have hv : ∀ v, g v * (cD D (g v) - C (D (b v)) * dX (g v)) = G.star (fun e => cD D (f e)) v * dX (g v) - G.star (fun e => dX (f e)) v * cD D (g v) := fun v => by
    have e1 := congrArg (cD D) (h1 v)
    have e2 := congrArg dX (h1 v)
    have m1 := G.map_star (cD D) (cD_zero D) (cD_add D) f v
    have m2 := G.map_star (dX (K := K)) (by simp [dX]) dX_add f v
    rw [cD_mul, cD_mul, cD_X, cD_add, cD_one, sub_eq_add_neg, cD_add, cD_one, ← neg_one_mul, cD_mul, cD_mul, cD_X, cD_C, m1,
      show cD D (-1 : K⟦X⟧) = 0 by rw [← map_one C, ← map_neg, cD_C]; simp] at e1
    rw [dX_mul, dX_mul, dX_X, dX_add, sub_eq_add_neg, dX_add, ← neg_one_mul, dX_mul, dX_mul, dX_X, dX_C, m2,
      show dX (-1 : K⟦X⟧) = 0 by rw [← map_one C, ← map_neg, dX_C], show dX (1 : K⟦X⟧) = 0 by rw [← map_one C, dX_C]] at e2
    refine mul_left_cancel₀ (X_ne_zero (R := K)) ?_
    linear_combination dX (g v) * e1 - cD D (g v) * e2 + X * cD D (g v) * h1 v
  let ι := algebraMap K⟦X⟧ (FractionRing K⟦X⟧)
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  have hι0 : ∀ {φ}, φ ≠ 0 → ι φ ≠ 0 := fun h => (map_ne_zero_iff ι hι).2 h
  have he : ∀ e, ι (cD D (f e)) * (ι (dX (g (G.fst e))) / ι (g (G.fst e)) + ι (dX (g (G.snd e))) / ι (g (G.snd e))) -
      ι (dX (f e)) * (ι (cD D (g (G.fst e))) / ι (g (G.fst e)) + ι (cD D (g (G.snd e))) / ι (g (G.snd e))) = ι (C (D (w e) / w e) * dX (f e)) := fun e => by
    have e1 := congrArg (cD D) (h2 e)
    have e2 := congrArg dX (h2 e)
    rw [cD_mul, cD_add, cD_one, cD_mul, cD_mul, cD_C] at e1
    rw [dX_mul, dX_add, dX_mul, dX_mul, dX_C, show dX (1 : K⟦X⟧) = 0 by rw [← map_one C, dX_C]] at e2
    have hq : C (D (w e)) = C (w e) * C (D (w e) / w e) := by rw [← map_mul, mul_div_cancel₀ _ (hw e)]
    rw [hq] at e1
    have e1' := congrArg ι e1
    have e2' := congrArg ι e2
    have e3' := congrArg ι (h2 e)
    simp only [map_mul, map_add, map_one, map_zero] at e1' e2' e3' ⊢
    have n1 := hι0 (hg (G.fst e))
    have n2 := hι0 (hg (G.snd e))
    have n3 := hι0 (hf e)
    have n4 : 1 + ι (f e) ≠ 0 := by rw [← map_one ι, ← map_add]; exact hι0 (hu (hf0 e))
    generalize ι (g (G.fst e)) = g1 at *
    generalize ι (g (G.snd e)) = g2 at *
    generalize ι (f e) = f0 at *
    generalize ι (dX (g (G.fst e))) = d1 at *
    generalize ι (dX (g (G.snd e))) = d2 at *
    generalize ι (cD D (g (G.fst e))) = c1 at *
    generalize ι (cD D (g (G.snd e))) = c2 at *
    generalize ι (dX (f e)) = df at *
    generalize ι (cD D (f e)) = cf at *
    generalize ι (C (w e)) = w0 at *
    generalize ι (C (D (w e) / w e)) = q at *
    have a1 : (1 + 2 * f0) * df = f0 * (1 + f0) * (d1 / g1 + d2 / g2) := by
      rw [e3']; field_simp; linear_combination e2'
    have a2 : (1 + 2 * f0) * cf = f0 * (1 + f0) * (q + c1 / g1 + c2 / g2) := by
      rw [e3']; field_simp; linear_combination e1'
    refine mul_left_cancel₀ (mul_ne_zero n3 n4) ?_
    linear_combination (-cf) * a1 + df * a2
  have hsum : ∑ v, cD D (g v) = ∑ v, C (D (b v)) * dX (g v) + ∑ e, C (D (w e) / w e) * dX (f e) := by
    apply hι
    have e1 : ∀ v, ι (cD D (g v)) = ι (C (D (b v)) * dX (g v)) + (G.star (fun e => ι (cD D (f e))) v * (ι (dX (g v)) / ι (g v)) -
        G.star (fun e => ι (dX (f e))) v * (ι (cD D (g v)) / ι (g v))) := fun v => by
      have := congrArg ι (hv v)
      rw [map_sub, map_mul, map_mul, map_mul, map_sub, G.map_star ι (map_zero ι) (map_add ι), G.map_star ι (map_zero ι) (map_add ι)] at this
      have n1 := hι0 (hg v)
      field_simp
      linear_combination this
    rw [map_sum, sum_congr rfl fun v _ => e1 v, sum_add_distrib, sum_sub_distrib, sum_star_mul, sum_star_mul, ← sum_sub_distrib,
      sum_congr rfl fun e _ => he e, map_add, map_sum, map_sum]
  have h0 : ∑ v, cD D (g v) = 0 := by
    rw [← cD_sum]; ext n; rw [coeff_cD, map_sum, hD, map_zero]
  have hY : dX (∑ v, C (D (b v)) * g v + ∑ e, C (D (w e) / w e) * f e) = 0 := by
    rw [dX_add, dX_sum, dX_sum, ← h0, hsum]
    simp only [dX_mul, dX_C, zero_mul, zero_add]
  have hY' := (mul_eq_zero.1 hY).resolve_left (pow_ne_zero 2 X_ne_zero)
  ext n
  cases n with
  | zero =>
    rw [map_add, map_sum, map_sum, map_zero, sum_eq_zero fun v _ => by rw [coeff_C_mul, hg0, mul_zero], sum_eq_zero fun e _ => by rw [coeff_C_mul, hf0, mul_zero], add_zero]
  | succ n =>
    have := congrArg (coeff n) hY'
    rw [coeff_derivative, map_zero] at this
    rw [map_zero]
    exact (mul_eq_zero.1 this).resolve_right (by exact_mod_cast n.succ_ne_zero)

end Multigraph

end IsoDos
