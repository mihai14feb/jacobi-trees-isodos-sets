import IsoDos.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.SymmDiff
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# Fourier coefficients in the signs of the edges
-/

open Finset

namespace IsoDos

/-- The sign of a Boolean. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem sg_true : sg true = 1 := rfl
@[simp] theorem sg_mul_self (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]
theorem sg_not (b : Bool) : sg (!b) = -sg b := by cases b <;> simp [sg]
theorem sg_ne_zero (b : Bool) : sg b ≠ 0 := by cases b <;> simp [sg]

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The coefficient of the product of the signs in `D` (up to the factor `2 ^ card E`). -/
def hat (D : Finset E) (F : (E → Bool) → ℝ) : ℝ := ∑ s, (∏ e ∈ D, sg (s e)) * F s

theorem hat_zero (D : Finset E) : hat D (fun _ => 0) = 0 := by simp [hat]

theorem hat_add (D : Finset E) (F F' : (E → Bool) → ℝ) : hat D (fun s => F s + F' s) = hat D F + hat D F' := by
  simp [hat, mul_add, sum_add_distrib]

theorem hat_mul (D : Finset E) (r : ℝ) (F : (E → Bool) → ℝ) : hat D (fun s => r * F s) = r * hat D F := by
  simp only [hat, mul_sum]
  exact sum_congr rfl fun s _ => by ring

theorem hat_sum {ι : Type*} (D : Finset E) (A : Finset ι) (F : ι → (E → Bool) → ℝ) :
    hat D (fun s => ∑ i ∈ A, F i s) = ∑ i ∈ A, hat D (F i) := by
  simp only [hat, mul_sum]
  exact sum_comm

theorem hat_sg (D : Finset E) (e : E) (F : (E → Bool) → ℝ) : hat D (fun s => sg (s e) * F s) = hat (symmDiff D {e}) F := by
  refine sum_congr rfl fun s _ => ?_
  by_cases h : e ∈ D
  · have h1 : symmDiff D {e} = D.erase e := by
      ext x; simp only [mem_symmDiff, mem_singleton, mem_erase]
      constructor
      · rintro (h2 | h2)
        · exact ⟨h2.2, h2.1⟩
        · exact absurd (h2.1 ▸ h) h2.2
      · exact fun h2 => Or.inl ⟨h2.2, h2.1⟩
    rw [h1, ← mul_prod_erase D _ h]
    linear_combination (∏ x ∈ D.erase e, sg (s x)) * F s * sg_mul_self (s e)
  · have h1 : symmDiff D {e} = insert e D := by
      ext x; simp only [mem_symmDiff, mem_singleton, mem_insert]
      constructor
      · rintro (h2 | h2)
        · exact Or.inr h2.1
        · exact Or.inl h2.1
      · rintro (h2 | h2)
        · exact Or.inr ⟨h2, h2 ▸ h⟩
        · exact Or.inl ⟨h2, fun h3 => h (h3 ▸ h2)⟩
    rw [h1, prod_insert h]
    ring

theorem hat_const {D : Finset E} (hD : D.Nonempty) (r : ℝ) : hat D (fun _ => r) = 0 := by
  obtain ⟨e, he⟩ := hD
  have hinv : Function.Involutive fun s : E → Bool => Function.update s e (!s e) := fun s => by simp
  have h1 : hat D (fun _ => r) = -hat D (fun _ => r) := by
    unfold hat
    refine (Equiv.sum_comp (hinv.toPerm _) _).symm.trans ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun s _ => ?_
    have h2 : ∏ x ∈ D, sg ((hinv.toPerm _) s x) = -∏ x ∈ D, sg (s x) := by
      rw [← mul_prod_erase D _ he, ← mul_prod_erase D (fun x => sg (s x)) he]
      have h3 : ∏ x ∈ D.erase e, sg ((hinv.toPerm _) s x) = ∏ x ∈ D.erase e, sg (s x) :=
        prod_congr rfl fun x hx => by simp [Function.Involutive.toPerm, Function.update_of_ne (mem_erase.1 hx).1]
      rw [h3]
      simp [Function.Involutive.toPerm, sg_not]
    rw [h2]; ring
  linarith

theorem hat_empty_const (r : ℝ) : hat (∅ : Finset E) (fun _ => r) = Fintype.card (E → Bool) * r := by
  simp [hat, Finset.card_univ]

/-- The function is a polynomial of degree at most `n` in the signs. -/
def Deg (n : ℕ) (F : (E → Bool) → ℝ) : Prop := ∀ D : Finset E, n < D.card → hat D F = 0

theorem Deg.mono {n n' : ℕ} (h : n ≤ n') {F : (E → Bool) → ℝ} (hF : Deg n F) : Deg n' F := fun D hD => hF D (by omega)

theorem deg_const (n : ℕ) (r : ℝ) : Deg n (fun _ : E → Bool => r) := fun D hD => hat_const (card_pos.1 (by omega)) r

theorem Deg.add {n : ℕ} {F F' : (E → Bool) → ℝ} (h : Deg n F) (h' : Deg n F') : Deg n fun s => F s + F' s := fun D hD => by
  rw [hat_add, h D hD, h' D hD, add_zero]

theorem Deg.mul {n : ℕ} {F : (E → Bool) → ℝ} (h : Deg n F) (r : ℝ) : Deg n fun s => r * F s := fun D hD => by
  rw [hat_mul, h D hD, mul_zero]

theorem Deg.sum {ι : Type*} {n : ℕ} (A : Finset ι) {F : ι → (E → Bool) → ℝ} (h : ∀ i ∈ A, Deg n (F i)) : Deg n fun s => ∑ i ∈ A, F i s :=
  fun D hD => by rw [hat_sum]; exact sum_eq_zero fun i hi => h i hi D hD

omit [Fintype E] in
theorem card_le_symmDiff (D : Finset E) (e : E) : D.card ≤ (symmDiff D {e}).card + 1 := by
  have h : D ⊆ insert e (symmDiff D {e}) := fun x hx => by
    by_cases h : x = e
    · exact mem_insert.2 (Or.inl h)
    · exact mem_insert_of_mem (mem_symmDiff.2 (Or.inl ⟨hx, by simpa using h⟩))
  exact (card_le_card h).trans (card_insert_le _ _)

theorem Deg.sg {n : ℕ} {F : (E → Bool) → ℝ} (h : Deg n F) (e : E) : Deg (n + 1) fun s => sg (s e) * F s := fun D hD => by
  rw [hat_sg]; exact h _ (by have := card_le_symmDiff D e; omega)

/-- All coefficients are nonnegative. -/
def Pos (F : (E → Bool) → ℝ) : Prop := ∀ D : Finset E, 0 ≤ hat D F

theorem pos_const {r : ℝ} (hr : 0 ≤ r) : Pos fun _ : E → Bool => r := fun D => by
  rcases D.eq_empty_or_nonempty with rfl | h
  · rw [hat_empty_const]; positivity
  · rw [hat_const h]

theorem Pos.add {F F' : (E → Bool) → ℝ} (h : Pos F) (h' : Pos F') : Pos fun s => F s + F' s := fun D => by
  rw [hat_add]; exact add_nonneg (h D) (h' D)

theorem Pos.mul {F : (E → Bool) → ℝ} (h : Pos F) {r : ℝ} (hr : 0 ≤ r) : Pos fun s => r * F s := fun D => by
  rw [hat_mul]; exact mul_nonneg hr (h D)

theorem Pos.sum {ι : Type*} (A : Finset ι) {F : ι → (E → Bool) → ℝ} (h : ∀ i ∈ A, Pos (F i)) : Pos fun s => ∑ i ∈ A, F i s :=
  fun D => by rw [hat_sum]; exact sum_nonneg fun i hi => h i hi D

theorem Pos.sg {F : (E → Bool) → ℝ} (h : Pos F) (e : E) : Pos fun s => sg (s e) * F s := fun D => by
  rw [hat_sg]; exact h _

omit [Fintype E] in
theorem symmDiff_insert_self {D : Finset E} {e : E} (h : e ∉ D) : symmDiff (insert e D) {e} = D := by
  ext x; simp only [mem_symmDiff, mem_singleton, mem_insert]
  constructor
  · rintro (h2 | h2)
    · exact h2.1.resolve_left h2.2
    · exact absurd (Or.inl h2.1) h2.2
  · exact fun h2 => Or.inl ⟨Or.inr h2, fun h3 => h (h3 ▸ h2)⟩

/-- The signed weights. -/
def tw (s : E → Bool) (a : E → ℝ) : E → ℝ := fun e => sg (s e) * a e

section ham

variable {V : Type*} [DecidableEq V] [Fintype V] (G : Multigraph V E)

omit [DecidableEq E] in
theorem tw_mulVec (b : V → ℝ) (a : E → ℝ) (s : E → Bool) (u : V → ℝ) (i : V) : (G.ham b (tw s a)).mulVec u i =
    b i * u i + ∑ e, (a e * (sg (s e) * if G.fst e = i then u (G.snd e) else 0) + a e * (sg (s e) * if G.snd e = i then u (G.fst e) else 0)) := by
  rw [G.ham_mulVec]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  rw [tw]; ring

theorem deg_mulVec {n : ℕ} (b : V → ℝ) (a : E → ℝ) {u : (E → Bool) → V → ℝ} (hu : ∀ i, Deg n fun s => u s i) (i : V) :
    Deg (n + 1) fun s => (G.ham b (tw s a)).mulVec (u s) i := by
  simp only [tw_mulVec]
  have h0 : ∀ (p : Prop) [Decidable p] (j : V), Deg n fun s => if p then u s j else 0 := fun p _ j => by
    by_cases h : p
    · simpa [h] using hu j
    · simpa [h] using deg_const (E := E) n 0
  exact (((hu i).mul _).mono (by omega)).add (Deg.sum _ fun e _ => (((h0 _ _).sg e).mul _).add (((h0 _ _).sg e).mul _))

theorem pos_mulVec {b : V → ℝ} {a : E → ℝ} (hb : ∀ v, 0 ≤ b v) (ha : ∀ e, 0 ≤ a e) {u : (E → Bool) → V → ℝ} (hu : ∀ i, Pos fun s => u s i)
    (i : V) : Pos fun s => (G.ham b (tw s a)).mulVec (u s) i := by
  simp only [tw_mulVec]
  have h0 : ∀ (p : Prop) [Decidable p] (j : V), Pos fun s => if p then u s j else 0 := fun p _ j => by
    by_cases h : p
    · simpa [h] using hu j
    · simpa [h] using pos_const (E := E) le_rfl
  exact ((hu i).mul (hb i)).add (Pos.sum _ fun e _ => (((h0 _ _).sg e).mul (ha e)).add (((h0 _ _).sg e).mul (ha e)))

/-- A step along an edge gives a positive coefficient. -/
theorem hat_mulVec_pos {b : V → ℝ} {a : E → ℝ} (hb : ∀ v, 0 ≤ b v) (ha : ∀ e, 0 < a e) {u : (E → Bool) → V → ℝ} (hu : ∀ i, Pos fun s => u s i)
    {e : E} {i j : V} (he : G.Joins e i j) {D : Finset E} (heD : e ∉ D) (hD : 0 < hat D fun s => u s j) :
    0 < hat (insert e D) fun s => (G.ham b (tw s a)).mulVec (u s) i := by
  simp only [tw_mulVec]
  have h0 : ∀ (p : Prop) [Decidable p] (j : V), Pos fun s => if p then u s j else 0 := fun p _ j => by
    by_cases h : p
    · simpa [h] using hu j
    · simpa [h] using pos_const (E := E) le_rfl
  rw [hat_add, hat_sum]
  refine add_pos_of_nonneg_of_pos ((hu i).mul (hb i) _) (sum_pos' (fun e' _ => ?_) ⟨e, mem_univ _, ?_⟩)
  · exact ((((h0 _ _).sg e').mul (ha e').le).add (((h0 _ _).sg e').mul (ha e').le)) _
  · rw [hat_add, hat_mul, hat_mul, hat_sg, hat_sg, symmDiff_insert_self heD, ← mul_add]
    refine mul_pos (ha e) ?_
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine add_pos_of_pos_of_nonneg ?_ (h0 _ _ _)
      simpa [h1, h2] using hD
    · refine add_pos_of_nonneg_of_pos (h0 _ _ _) ?_
      simpa [h1, h2] using hD

end ham

end IsoDos
