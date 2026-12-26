import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Integrating out an arm

An arm of a graph is a path whose interior vertices have degree two. The solution of the equations of the Green's functions on the arm
is expressed through its values at the two ends and one more power series `h`.
-/

open Finset PowerSeries

namespace IsoDos

local notation "𝓢" => PowerSeries ℝ

/-- The power series `X ^ n * μ (1 / X)`, where `μ` is the characteristic polynomial of the path with potentials `b 0, …, b (n - 1)` and
squared weights `w 1, …, w (n - 1)`. -/
noncomputable def armP (b w : ℕ → ℝ) : ℕ → 𝓢
  | 0 => 1
  | 1 => 1 - X * C (b 0)
  | n + 2 => (1 - X * C (b (n + 1))) * armP b w (n + 1) - C (w (n + 1)) * X ^ 2 * armP b w n

/-- The same for the path without its first vertex. -/
noncomputable def armQ (b w : ℕ → ℝ) : ℕ → 𝓢
  | 0 => 0
  | 1 => 1
  | n + 2 => (1 - X * C (b (n + 1))) * armQ b w (n + 1) - C (w (n + 1)) * X ^ 2 * armQ b w n

/-- The same for the path without its last vertex. -/
noncomputable def armR (b w : ℕ → ℝ) : ℕ → 𝓢
  | 0 => 0
  | n + 1 => armP b w n

variable (b w : ℕ → ℝ)

theorem armP_succ (n : ℕ) : armP b w (n + 1) = (1 - X * C (b n)) * armP b w n - C (w n) * X ^ 2 * armR b w n := by
  cases n with
  | zero => simp [armP, armR]
  | succ n => rfl

theorem constantCoeff_armP (n : ℕ) : constantCoeff (armP b w n) = 1 := by
  induction n with
  | zero => simp [armP]
  | succ n ih => rw [armP_succ]; simp [ih]

theorem armP_mul_inv (n : ℕ) : armP b w n * (armP b w n)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_armP]; exact one_ne_zero)

theorem casoratian (n : ℕ) : C (w 0) * (armQ b w (n + 1) * armP b w n - armQ b w n * armP b w (n + 1)) =
    C (∏ j ∈ range (n + 1), w j) * X ^ (2 * n) := by
  induction n with
  | zero => simp [armP, armQ]
  | succ n ih =>
    rw [prod_range_succ, map_mul, show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]
    simp only [armP, armQ]
    linear_combination (C (w (n + 1)) * X ^ 2) * ih

/-- Integrating out one vertex. -/
theorem integrate_out {x y A B : 𝓢} (hx0 : constantCoeff x = 0) (hy0 : constantCoeff y = 0)
    (hx : x * (1 + x) = A * (1 + x + y)) (hy : y * (1 + y) = B * (1 + x + y)) :
    x - A = y - B ∧ (x - A) * (1 + (x - A)) = A * B ∧ (1 + x) * (1 + y) = (1 + (x - A)) * (1 + x + y) := by
  have h1 : (x - A - (y - B)) * (1 + x + y) = 0 := by linear_combination hx - hy
  have h2 : (1 + x + y : 𝓢) ≠ 0 := fun h => by
    have := congrArg constantCoeff h
    simp [hx0, hy0] at this
  have h3 : x - A = y - B := sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right h2)
  have h4 : y = B + (x - A) := by rw [h3]; ring
  refine ⟨h3, ?_, ?_⟩
  · rw [h4] at hx; linear_combination hx
  · rw [h4] at hx ⊢; linear_combination -hx

/-- **Integrating out an arm.** The interior vertices of the arm are `1, …, n` and its ends are `0` and `n + 1`. -/
theorem integrate_arm {u f : ℕ → 𝓢} (n : ℕ) (hf0 : ∀ j ≤ n, constantCoeff (f j) = 0)
    (h1 : ∀ j < n, u (j + 1) * (1 - X * C (b j)) = 1 + f j + f (j + 1))
    (h2 : ∀ j ≤ n, f j * (1 + f j) = C (w j) * (X * u j) * (X * u (j + 1))) :
    ∃ h : 𝓢, constantCoeff h = 0 ∧ f 0 * armP b w n = C (w 0) * X ^ 2 * armQ b w n * u 0 + h * armP b w n ∧
      f n * armP b w n = C (w n) * X ^ 2 * armR b w n * u (n + 1) + h * armP b w n ∧
      h * (1 + h) * armP b w n ^ 2 = C (∏ j ∈ range (n + 1), w j) * X ^ (2 * n + 2) * u 0 * u (n + 1) ∧
      ∏ j ∈ range (n + 1), (1 + f j) = (1 + h) * armP b w n * ∏ j ∈ range n, u (j + 1) := by
  induction n with
  | zero =>
    refine ⟨f 0, hf0 0 le_rfl, by simp [armP, armQ], by simp [armP, armR], ?_, by simp [armP]⟩
    rw [h2 0 le_rfl]; simp [armP]; ring
  | succ n ih =>
    obtain ⟨h, hh0, hi, hii, hiii, hiv⟩ := ih (fun j hj => hf0 j (by omega)) (fun j hj => h1 j (by omega)) fun j hj => h2 j (by omega)
    set p := armP b w n
    set p' := armP b w (n + 1) with hp'
    set W := C (∏ j ∈ range (n + 1), w j)
    have hp1 : p * p⁻¹ = 1 := armP_mul_inv b w n
    have hp2 : p' * p'⁻¹ = 1 := armP_mul_inv b w (n + 1)
    have hrec : p' = (1 - X * C (b n)) * p - C (w n) * X ^ 2 * armR b w n := armP_succ b w n
    have hu : u (n + 1) * p' = p * (1 + h + f (n + 1)) := by
      rw [hrec]; linear_combination p * h1 n (by omega) + hii
    set A := W * X ^ (2 * n + 2) * u 0 * p⁻¹ * p'⁻¹ with hA
    set B := C (w (n + 1)) * X ^ 2 * p * u (n + 2) * p'⁻¹ with hB
    have hA' : A * p * p' = W * X ^ (2 * n + 2) * u 0 := by
      rw [hA]; linear_combination (W * X ^ (2 * n + 2) * u 0 * p'⁻¹ * p') * hp1 + (W * X ^ (2 * n + 2) * u 0) * hp2
    have hB' : B * p' = C (w (n + 1)) * X ^ 2 * p * u (n + 2) := by
      rw [hB]; linear_combination (C (w (n + 1)) * X ^ 2 * p * u (n + 2)) * hp2
    have hx : h * (1 + h) = A * (1 + h + f (n + 1)) := by
      have h3 : (h * (1 + h) - A * (1 + h + f (n + 1))) * (p ^ 2 * p') = 0 := by
        linear_combination p' * hiii - (p * (1 + h + f (n + 1))) * hA' + (W * X ^ (2 * n + 2) * u 0) * hu
      have h4 : (p ^ 2 * p' : 𝓢) ≠ 0 := mul_ne_zero (pow_ne_zero _ (left_ne_zero_of_mul_eq_one hp1)) (left_ne_zero_of_mul_eq_one hp2)
      exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right h4)
    have hy : f (n + 1) * (1 + f (n + 1)) = B * (1 + h + f (n + 1)) := by
      have h3 : (f (n + 1) * (1 + f (n + 1)) - B * (1 + h + f (n + 1))) * p' = 0 := by
        linear_combination p' * h2 (n + 1) le_rfl - (1 + h + f (n + 1)) * hB' + (C (w (n + 1)) * X ^ 2 * u (n + 2)) * hu
      exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (left_ne_zero_of_mul_eq_one hp2))
    have hA0 : constantCoeff A = 0 := by simp [hA]
    obtain ⟨h5, h6, h7⟩ := integrate_out hh0 (hf0 _ le_rfl) hx hy
    refine ⟨h - A, by rw [map_sub, hh0, hA0, sub_zero], ?_, ?_, ?_, ?_⟩
    · have h8 : C (w 0) * (armQ b w (n + 1) * p - armQ b w n * p') = W * X ^ (2 * n) := casoratian b w n
      have h9 : (f 0 * p' - (C (w 0) * X ^ 2 * armQ b w (n + 1) * u 0 + (h - A) * p')) * p = 0 := by
        linear_combination p' * hi + hA' - (X ^ 2 * u 0) * h8
      exact sub_eq_zero.1 ((mul_eq_zero.1 h9).resolve_right (left_ne_zero_of_mul_eq_one hp1))
    · rw [h5]
      change _ = C (w (n + 1)) * X ^ 2 * p * u (n + 2) + _
      linear_combination hB'
    · rw [h6, prod_range_succ, map_mul]
      have h9 : (A * B * p' ^ 2 - W * C (w (n + 1)) * X ^ (2 * (n + 1) + 2) * u 0 * u (n + 1 + 1)) * p = 0 := by
        linear_combination (B * p') * hA' + (W * X ^ (2 * n + 2) * u 0) * hB'
      exact sub_eq_zero.1 ((mul_eq_zero.1 h9).resolve_right (left_ne_zero_of_mul_eq_one hp1))
    · rw [prod_range_succ, hiv, prod_range_succ]
      linear_combination (p * ∏ j ∈ range n, u (j + 1)) * h7 - ((1 + (h - A)) * ∏ j ∈ range n, u (j + 1)) * hu

end IsoDos
