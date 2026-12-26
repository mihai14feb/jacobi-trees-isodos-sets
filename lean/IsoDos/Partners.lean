import IsoDos.Moments
import IsoDos.Theta
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Partners on theta graphs

`theta_partners`: two parameters on a theta graph have the same density of states if they have the same characteristic polynomials of the arms,
the same products of the weights along the arms, and the same product of the two characteristic polynomials of the graph without one hub.
-/

open Finset Polynomial

namespace IsoDos

/-- The characteristic polynomial of the path with potentials `b 0, …, b (n - 1)` and squared weights `w 1, …, w (n - 1)`, by the three-term
recursion. -/
noncomputable def pathPoly (b w : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X - C (b 0)
  | n + 2 => (X - C (b (n + 1))) * pathPoly b w (n + 1) - C (w (n + 1)) * pathPoly b w n

/-- The characteristic polynomial of the path without its first vertex; zero if there is no first vertex. -/
noncomputable def pathTail (b w : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => 0
  | 1 => 1
  | n + 2 => (X - C (b (n + 1))) * pathTail b w (n + 1) - C (w (n + 1)) * pathTail b w n

/-- The characteristic polynomial of the path without its last vertex; zero if there is no last vertex. -/
noncomputable def pathInit (b w : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => 0
  | n + 1 => pathPoly b w n

/-- The power series `X ^ n * p (1 / X)`. -/
noncomputable def revSeries (n : ℕ) (p : ℝ[X]) : PowerSeries ℝ := (reflect n p : ℝ[X])

theorem rv_add (n : ℕ) (p q : ℝ[X]) : revSeries n (p + q) = revSeries n p + revSeries n q := by simp [revSeries, reflect_add]
theorem rv_sub (n : ℕ) (p q : ℝ[X]) : revSeries n (p - q) = revSeries n p - revSeries n q := by
  rw [eq_sub_iff_add_eq, ← rv_add, sub_add_cancel]
theorem rv_zero (n : ℕ) : revSeries n 0 = 0 := by simp [revSeries]
theorem rv_C_mul (n : ℕ) (r : ℝ) (p : ℝ[X]) : revSeries n (C r * p) = PowerSeries.C r * revSeries n p := by simp [revSeries, reflect_C_mul]
theorem rv_sum {ι : Type*} (s : Finset ι) (n : ℕ) (p : ι → ℝ[X]) : revSeries n (∑ i ∈ s, p i) = ∑ i ∈ s, revSeries n (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rv_zero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, rv_add, ih]
theorem rv_mul {m n : ℕ} {p q : ℝ[X]} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) : revSeries (m + n) (p * q) = revSeries m p * revSeries n q := by
  simp [revSeries, reflect_mul p q hp hq]
theorem rv_zero_one : revSeries 0 1 = 1 := by
  have : reflect 0 (1 : ℝ[X]) = 1 := by ext n; simp [coeff_reflect, coeff_one, revAt]
  simp [revSeries, this]
theorem rv_one_one : revSeries 1 1 = PowerSeries.X := by
  have : reflect 1 (1 : ℝ[X]) = X := by simpa using reflect_C_mul_X_pow 1 0 (1 : ℝ)
  simp [revSeries, this]
theorem rv_one_X : revSeries 1 X = 1 := by
  have : reflect 1 (X : ℝ[X]) = 1 := by simpa using reflect_C_mul_X_pow 1 1 (1 : ℝ)
  simp [revSeries, this]
theorem rv_succ {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) : revSeries (n + 1) p = PowerSeries.X * revSeries n p := by
  have := rv_mul hp (natDegree_one (R := ℝ).le.trans zero_le_one)
  rwa [mul_one, rv_one_one, mul_comm] at this
theorem rv_linear (r : ℝ) : revSeries 1 (X - C r) = 1 - PowerSeries.X * PowerSeries.C r := by
  rw [rv_sub, rv_one_X, ← mul_one (C r), rv_C_mul, rv_one_one, mul_comm]
theorem natDegree_linear (r : ℝ) : (X - C r : ℝ[X]).natDegree ≤ 1 := (natDegree_X_sub_C r).le

variable (b w : ℕ → ℝ)

theorem natDegree_pathPoly : ∀ n, (pathPoly b w n).natDegree ≤ n ∧ (pathPoly b w (n + 1)).natDegree ≤ n + 1
  | 0 => ⟨by simp [pathPoly], natDegree_linear _⟩
  | n + 1 => ⟨(natDegree_pathPoly n).2, by
      refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) ((natDegree_C_mul_le _ _).trans ?_))
      · have := (natDegree_pathPoly n).2; have := natDegree_linear (b (n + 1)); omega
      · have := (natDegree_pathPoly n).1; omega⟩

theorem natDegree_pathTail : ∀ n, (pathTail b w n).natDegree ≤ n ∧ (pathTail b w (n + 1)).natDegree ≤ n + 1
  | 0 => ⟨by simp [pathTail], by simp [pathTail]⟩
  | n + 1 => ⟨(natDegree_pathTail n).2, by
      refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) ((natDegree_C_mul_le _ _).trans ?_))
      · have := (natDegree_pathTail n).2; have := natDegree_linear (b (n + 1)); omega
      · have := (natDegree_pathTail n).1; omega⟩

theorem natDegree_pathInit (n : ℕ) : (pathInit b w n).natDegree ≤ n := by
  cases n with
  | zero => simp [pathInit]
  | succ n => exact (natDegree_pathPoly b w n).1.trans (Nat.le_succ n)

theorem rv_pathPoly : ∀ n, revSeries n (pathPoly b w n) = armP b w n ∧ revSeries (n + 1) (pathPoly b w (n + 1)) = armP b w (n + 1)
  | 0 => ⟨by simp [pathPoly, armP, rv_zero_one], by simp [pathPoly, armP, rv_linear]⟩
  | n + 1 => ⟨(rv_pathPoly n).2, by
      have h1 := (natDegree_pathPoly b w n).1
      rw [pathPoly, armP, rv_sub, rv_C_mul, rv_succ (h1.trans (Nat.le_succ n)), rv_succ h1, (rv_pathPoly n).1, show n + 1 + 1 = 1 + (n + 1) by ring,
        rv_mul (natDegree_linear _) (natDegree_pathPoly b w n).2, (rv_pathPoly n).2, rv_linear]
      ring⟩

theorem rv_pathTail : ∀ n, revSeries n (pathTail b w n) = PowerSeries.X * armQ b w n ∧ revSeries (n + 1) (pathTail b w (n + 1)) = PowerSeries.X * armQ b w (n + 1)
  | 0 => ⟨by simp [pathTail, armQ, rv_zero], by simp [pathTail, armQ, rv_one_one]⟩
  | n + 1 => ⟨(rv_pathTail n).2, by
      have h1 := (natDegree_pathTail b w n).1
      rw [pathTail, armQ, rv_sub, rv_C_mul, rv_succ (h1.trans (Nat.le_succ n)), rv_succ h1, (rv_pathTail n).1, show n + 1 + 1 = 1 + (n + 1) by ring,
        rv_mul (natDegree_linear _) (natDegree_pathTail b w n).2, (rv_pathTail n).2, rv_linear]
      ring⟩

theorem rv_pathInit (n : ℕ) : revSeries n (pathInit b w n) = PowerSeries.X * armR b w n := by
  cases n with
  | zero => simp [pathInit, armR, rv_zero]
  | succ n => rw [pathInit, armR, rv_succ (natDegree_pathPoly b w n).1, (rv_pathPoly b w n).1]

theorem rv_prod {ι : Type*} (s : Finset ι) {n : ι → ℕ} {p : ι → ℝ[X]} (hp : ∀ i ∈ s, (p i).natDegree ≤ n i) :
    revSeries (∑ i ∈ s, n i) (∏ i ∈ s, p i) = ∏ i ∈ s, revSeries (n i) (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rv_zero_one]
  | insert i s hi ih =>
    have h1 : ∀ j ∈ s, (p j).natDegree ≤ n j := fun j hj => hp j (mem_insert_of_mem hj)
    rw [sum_insert hi, prod_insert hi, prod_insert hi, rv_mul (hp i (mem_insert_self _ _)) ((natDegree_prod_le _ _).trans (sum_le_sum h1)), ih h1]

namespace Multigraph

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (b : Bool ⊕ (Σ i, Fin (n i)) → ℝ) (a : (Σ i, Fin (n i + 1)) → ℝ)

/-- The characteristic polynomial of the arm `i` of a theta graph. -/
noncomputable def armPoly (i : ι) : ℝ[X] := pathPoly (armPot n b i) (armWt n a i) (n i)

/-- The characteristic polynomial of the theta graph without its right hub, expanded at the left hub. -/
noncomputable def hubPolyL : ℝ[X] := (X - C (b (.inl false))) * ∏ i, armPoly n b a i -
  ∑ i, C (armWt n a i 0) * (pathTail (armPot n b i) (armWt n a i) (n i) * ∏ j ∈ univ.erase i, armPoly n b a j)

/-- The characteristic polynomial of the theta graph without its left hub, expanded at the right hub. -/
noncomputable def hubPolyR : ℝ[X] := (X - C (b (.inl true))) * ∏ i, armPoly n b a i -
  ∑ i, C (armWt n a i (n i)) * (pathInit (armPot n b i) (armWt n a i) (n i) * ∏ j ∈ univ.erase i, armPoly n b a j)

theorem hub_poly_aux {c : ℝ} {p y : ι → ℝ[X]} {r : ι → ℝ} {q z : ι → PowerSeries ℝ} (hp : ∀ i, (p i).natDegree ≤ n i) (hy : ∀ i, (y i).natDegree ≤ n i)
    (hq : ∀ i, revSeries (n i) (p i) = q i) (hz : ∀ i, revSeries (n i) (y i) = PowerSeries.X * z i) :
    revSeries (1 + ∑ i, n i) ((X - C c) * ∏ i, p i - ∑ i, C (r i) * (y i * ∏ j ∈ univ.erase i, p j)) =
      (1 - PowerSeries.X * PowerSeries.C c) * ∏ i, q i - ∑ i, PowerSeries.C (r i) * PowerSeries.X ^ 2 * z i * ∏ j ∈ univ.erase i, q j ∧
    ((X - C c) * ∏ i, p i - ∑ i, C (r i) * (y i * ∏ j ∈ univ.erase i, p j)).natDegree ≤ 1 + ∑ i, n i := by
  have h1 : ∀ s : Finset ι, (∏ i ∈ s, p i).natDegree ≤ ∑ i ∈ s, n i := fun s => (natDegree_prod_le _ _).trans (sum_le_sum fun i _ => hp i)
  have h2 : ∀ i, (y i * ∏ j ∈ univ.erase i, p j).natDegree ≤ ∑ i, n i := fun i => by
    rw [← add_sum_erase _ _ (mem_univ i)]
    exact natDegree_mul_le.trans (add_le_add (hy i) (h1 _))
  constructor
  · rw [rv_sub, rv_mul (natDegree_linear _) (h1 _), rv_linear, rv_prod _ fun i _ => hp i, rv_sum, prod_congr rfl fun i _ => hq i]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [rv_C_mul, add_comm 1, rv_succ (h2 i), ← add_sum_erase _ _ (mem_univ i), rv_mul (hy i) (h1 _), rv_prod _ fun i _ => hp i, hz,
      prod_congr rfl fun i _ => hq i]
    ring
  · refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (add_le_add (natDegree_linear _) (h1 _))) ?_)
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans ((h2 i).trans (Nat.le_add_left _ _))

theorem rv_hubPolyL : revSeries (1 + ∑ i, n i) (hubPolyL n b a) = hubL n b a ∧ (hubPolyL n b a).natDegree ≤ 1 + ∑ i, n i :=
  hub_poly_aux n (fun i => (natDegree_pathPoly _ _ (n i)).1) (fun i => (natDegree_pathTail _ _ (n i)).1) (fun i => (rv_pathPoly _ _ (n i)).1)
    fun i => (rv_pathTail _ _ (n i)).1

theorem rv_hubPolyR : revSeries (1 + ∑ i, n i) (hubPolyR n b a) = hubR n b a ∧ (hubPolyR n b a).natDegree ≤ 1 + ∑ i, n i :=
  hub_poly_aux n (fun i => (natDegree_pathPoly _ _ (n i)).1) (fun i => natDegree_pathInit _ _ (n i)) (fun i => (rv_pathPoly _ _ (n i)).1)
    fun i => rv_pathInit _ _ (n i)

/-- **Partners on theta graphs.** Every parameter with positive weights, the same characteristic polynomials of the arms, the same products of
the weights along the arms and the same product `hubPolyL * hubPolyR` has the same density of states. -/
theorem theta_partners {θ θ' : (Bool ⊕ (Σ i, Fin (n i)) → ℝ) × ((Σ i, Fin (n i + 1)) → ℝ)} (hpos : ∀ e, 0 < θ'.2 e)
    (h1 : ∀ i, armPoly n θ'.1 θ'.2 i = armPoly n θ.1 θ.2 i) (h2 : ∀ i, ∏ j, θ'.2 ⟨i, j⟩ = ∏ j, θ.2 ⟨i, j⟩)
    (h3 : hubPolyL n θ'.1 θ'.2 * hubPolyR n θ'.1 θ'.2 = hubPolyL n θ.1 θ.2 * hubPolyR n θ.1 θ.2) : θ' ∈ (theta n).isoDos θ := by
  refine ⟨hpos, ((theta n).dos_eq_iff _ _ _ _).2 (theta_moments n (fun i => ?_) (fun i => ?_) ?_)⟩
  · rw [← (rv_pathPoly _ _ _).1, ← (rv_pathPoly _ _ _).1]; exact congrArg _ (h1 i)
  · have h4 : ∀ a : (Σ i, Fin (n i + 1)) → ℝ, ∏ j ∈ range (n i + 1), armWt n a i j = (∏ j, a ⟨i, j⟩) ^ 2 := fun a => by
      rw [← prod_pow, ← Fin.prod_univ_eq_prod_range (fun j => armWt n a i j)]
      exact prod_congr rfl fun j _ => armExt_of_lt n _ j.2
    rw [h4, h4, h2]
  · rw [← (rv_hubPolyL n θ'.1 θ'.2).1, ← (rv_hubPolyR n θ'.1 θ'.2).1, ← (rv_hubPolyL n θ.1 θ.2).1, ← (rv_hubPolyR n θ.1 θ.2).1,
      ← rv_mul (rv_hubPolyL n θ'.1 θ'.2).2 (rv_hubPolyR n θ'.1 θ'.2).2, h3, rv_mul (rv_hubPolyL n θ.1 θ.2).2 (rv_hubPolyR n θ.1 θ.2).2]

end Multigraph

end IsoDos
