import IsoDos.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# An edge that can be contracted

A connected graph with `card V + 1 ≤ card E` and at least two vertices has an edge from `x` to `y ≠ x` and a closed trail at `x` that
avoids `y`, unless it has exactly two vertices and no loops.
-/

open Finset

namespace IsoDos.Multigraph

variable {V E : Type*} [DecidableEq E] (G : Multigraph V E)

/-- There is a trail from `u` to `v` that uses exactly the edges in the set `C`, each one once. -/
inductive Trail : V → V → Finset E → Prop
  | single {e : E} {u v : V} : G.Joins e u v → Trail u v {e}
  | cons {e : E} {u v w : V} {C : Finset E} : G.Joins e u v → e ∉ C → Trail v w C → Trail u w (insert e C)

/-- `v` is an end of an edge in `C`. -/
def Touch (C : Finset E) (v : V) : Prop := ∃ e ∈ C, G.fst e = v ∨ G.snd e = v

variable {G}

theorem Trail.append {u v w : V} {C C' : Finset E} (h : G.Trail u v C) (h' : G.Trail v w C') (hd : Disjoint C C') : G.Trail u w (C ∪ C') := by
  induction h with
  | single he =>
    rw [← insert_eq]
    exact .cons he (disjoint_singleton_left.1 hd) h'
  | @cons e u v' v C he heC _ ih =>
    rw [disjoint_insert_left] at hd
    rw [insert_union]
    exact .cons he (by simp [heC, hd.1]) (ih h' hd.2)

theorem Trail.split {u w : V} {C : Finset E} (h : G.Trail u w C) {v : V} (hv : G.Touch C v) :
    v = u ∨ v = w ∨ ∃ C₁ C₂, Disjoint C₁ C₂ ∧ C = C₁ ∪ C₂ ∧ G.Trail u v C₁ ∧ G.Trail v w C₂ := by
  have key : ∀ {e : E} {a b : V}, G.Joins e a b → (G.fst e = v ∨ G.snd e = v) → v = a ∨ v = b := by
    rintro e a b (⟨h1, h2⟩ | ⟨h1, h2⟩) (h3 | h3)
    · exact Or.inl (h3.symm.trans h1)
    · exact Or.inr (h3.symm.trans h2)
    · exact Or.inr (h3.symm.trans h1)
    · exact Or.inl (h3.symm.trans h2)
  induction h with
  | single he =>
    obtain ⟨e', h1, h2⟩ := hv
    rw [mem_singleton.1 h1] at h2
    exact (key he h2).imp_right Or.inl
  | @cons e u v' w C he heC ht ih =>
    have h3 : v = v' → ∃ C₁ C₂, Disjoint C₁ C₂ ∧ insert e C = C₁ ∪ C₂ ∧ G.Trail u v C₁ ∧ G.Trail v w C₂ := by
      rintro rfl
      exact ⟨{e}, C, disjoint_singleton_left.2 heC, insert_eq _ _, .single he, ht⟩
    obtain ⟨e', h1, h2⟩ := hv
    rcases mem_insert.1 h1 with rfl | h1
    · exact (key he h2).imp_right fun h => Or.inr (h3 h)
    · rcases ih ⟨e', h1, h2⟩ with h | h | ⟨C₁, C₂, h4, rfl, h5, h6⟩
      · exact Or.inr (Or.inr (h3 h))
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr ⟨insert e C₁, C₂, ?_, (insert_union _ _ _).symm, .cons he (fun h => heC (mem_union_left _ h)) h5, h6⟩)
        exact disjoint_insert_left.2 ⟨fun h => heC (mem_union_right _ h), h4⟩

theorem Trail.rotate {u v : V} {C : Finset E} (h : G.Trail u u C) (hv : G.Touch C v) : G.Trail v v C := by
  rcases h.split hv with rfl | rfl | ⟨C₁, C₂, h1, rfl, h2, h3⟩
  · exact h
  · exact h
  · rw [union_comm]; exact h3.append h2 h1.symm

theorem Trail.touch_left {u w : V} {C : Finset E} (h : G.Trail u w C) : G.Touch C u := by
  cases h with
  | @single e _ _ he => exact ⟨e, mem_singleton_self _, he.imp And.left And.right⟩
  | @cons e _ _ _ C he => exact ⟨e, mem_insert_self _ _, he.imp And.left And.right⟩

theorem exists_trail {A : Finset E} {u v : V} (h : Relation.ReflTransGen (fun a b => ∃ e ∈ A, G.Joins e a b) u v) :
    u = v ∨ ∃ C ⊆ A, G.Trail u v C := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl rfl
  | @head a b hab _ ih =>
    obtain ⟨e, heA, he⟩ := hab
    rcases ih with rfl | ⟨C, hC, ht⟩
    · exact Or.inr ⟨{e}, singleton_subset_iff.2 heA, .single he⟩
    · by_cases heC : e ∈ C
      · rcases ht.split ⟨e, heC, he.imp And.left And.right⟩ with rfl | rfl | ⟨C₁, C₂, h1, rfl, h2, h3⟩
        · exact Or.inr ⟨C, hC, ht⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨C₂, (subset_union_right).trans hC, h3⟩
      · exact Or.inr ⟨insert e C, insert_subset heA hC, .cons he heC ht⟩

omit [DecidableEq E] in
theorem Connected.exit (h : G.Connected) {T : V → Prop} {u v : V} (hu : T u) (hv : ¬ T v) : ∃ f x y, T x ∧ ¬ T y ∧ G.Joins f x y := by
  have h1 := h u v
  induction h1 with
  | refl => exact absurd hu hv
  | @tail b c _ hbc ih =>
    by_cases hb : T b
    · obtain ⟨f, hf⟩ := hbc; exact ⟨f, b, c, hb, hv, hf⟩
    · exact ih hb

variable [Fintype V] [DecidableEq V]

/-- With at least as many edges as vertices there is a cycle. Here all edges avoid `y`, so one edge less is enough. -/
theorem exists_return {y : V} {A : Finset E} (hA : ∀ e ∈ A, G.fst e ≠ y ∧ G.snd e ≠ y) (h2 : 2 ≤ Fintype.card V) (hc : Fintype.card V ≤ A.card + 1) :
    ∃ e ∈ A, Relation.ReflTransGen (fun a b => ∃ e' ∈ A.erase e, G.Joins e' a b) (G.snd e) (G.fst e) := by
  classical
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, v₀ ≠ y := Fintype.exists_ne_of_one_lt_card (by omega) y
  set W := {v : V // v ≠ y ∧ v ≠ v₀}
  have hW : Fintype.card W + 2 = Fintype.card V := by
    have h1 : Fintype.card W = ((univ.erase y).erase v₀).card := by
      rw [Fintype.card_subtype]; congr 1; ext v; simp [and_comm]
    rw [h1, card_erase_of_mem (by simp [hv₀]), card_erase_of_mem (mem_univ _), card_univ]; omega
  let D : E → V → ℝ := fun e v => (if G.snd e = v then 1 else 0) - if G.fst e = v then 1 else 0
  have hli : ¬ LinearIndependent ℝ fun (e : A) (v : W) => D e v.1 := fun h => by
    have := h.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
    omega
  obtain ⟨c, hc0, ⟨e₀, he₀⟩, hne⟩ := Fintype.not_linearIndependent_iff.1 hli
  set T : V → ℝ := fun v => ∑ e : A, c e * D e v with hT
  have hT1 : ∀ v, v ≠ y → v ≠ v₀ → T v = 0 := fun v h3 h4 => by
    have := congrFun hc0 ⟨v, h3, h4⟩
    simpa [hT, Finset.sum_apply] using this
  have hTy : T y = 0 := sum_eq_zero fun e _ => by simp [D, (hA e e.2).1, (hA e e.2).2]
  have hTs : ∑ v, T v = 0 := by
    simp only [hT]
    rw [sum_comm]
    refine sum_eq_zero fun e _ => ?_
    rw [← mul_sum]; simp [D, sum_sub_distrib]
  have hT0 : ∀ v, T v = 0 := fun v => by
    by_cases h3 : v = y
    · rw [h3, hTy]
    by_cases h4 : v = v₀
    · rw [h4, ← hTs, Finset.sum_eq_single v₀ (fun u _ hu => ?_) (fun h => absurd (mem_univ _) h)]
      by_cases h5 : u = y
      · rw [h5, hTy]
      · exact hT1 u h5 hu
    · exact hT1 v h3 h4
  refine ⟨e₀, he₀, ?_⟩
  by_contra hcon
  set R : V → Prop := fun v => Relation.ReflTransGen (fun a b => ∃ e' ∈ A.erase e₀, G.Joins e' a b) (G.snd e₀) v with hR
  have h3 : ∑ v, T v * (if R v then 1 else 0) = 0 := sum_eq_zero fun v _ => by rw [hT0, zero_mul]
  have h4 : ∀ e : A, ∑ v, D e v * (if R v then 1 else 0) = (if R (G.snd e) then 1 else 0) - if R (G.fst e) then 1 else 0 := fun e => by
    simp only [D, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  simp only [hT, sum_mul] at h3
  rw [sum_comm] at h3
  simp only [mul_assoc, ← mul_sum] at h3
  simp only [h4] at h3
  rw [Finset.sum_eq_single ⟨e₀, he₀⟩ (fun e _ he => ?_) (fun h => absurd (mem_univ _) h)] at h3
  · rw [ite_eq_left (show R (G.snd e₀) from .refl), ite_eq_right hcon] at h3
    exact hne (by simpa using h3)
  · have h5 : (e : E) ∈ A.erase e₀ := mem_erase.2 ⟨fun h => he (Subtype.ext h), e.2⟩
    have h6 : R (G.snd e) ↔ R (G.fst e) := ⟨fun h => h.tail ⟨e, h5, Or.inr ⟨rfl, rfl⟩⟩, fun h => h.tail ⟨e, h5, Or.inl ⟨rfl, rfl⟩⟩⟩
    simp [h6]

omit [DecidableEq E] in
theorem exists_small_degree [Fintype E] (hl : ∀ e, G.fst e ≠ G.snd e) (h3 : 3 ≤ Fintype.card V) (hq : Fintype.card V + 1 ≤ Fintype.card E) :
    ∃ y, Fintype.card V ≤ (univ.filter fun e => G.fst e ≠ y ∧ G.snd e ≠ y).card + 1 := by
  by_contra hcon
  push Not at hcon
  have h1 : ∑ y, (univ.filter fun e => G.fst e ≠ y ∧ G.snd e ≠ y).card = Fintype.card E * (Fintype.card V - 2) := by
    simp only [card_filter]
    rw [sum_comm, ← card_univ, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun e _ => ?_
    rw [← card_filter]
    have : (univ.filter fun y => G.fst e ≠ y ∧ G.snd e ≠ y) = (univ.erase (G.fst e)).erase (G.snd e) := by
      ext v; simp [and_comm, eq_comm]
    rw [this, card_erase_of_mem (by simp [(hl e).symm]), card_erase_of_mem (mem_univ _), card_univ]; omega
  have h2 : ∑ y, (univ.filter fun e => G.fst e ≠ y ∧ G.snd e ≠ y).card ≤ ∑ _y : V, (Fintype.card V - 2) :=
    sum_le_sum fun y _ => by have := hcon y; omega
  rw [h1, sum_const, card_univ, smul_eq_mul] at h2
  have := Nat.le_of_mul_le_mul_right h2 (by omega)
  omega

/-- **The edge that is contracted.** -/
theorem exists_contractible [Fintype E] (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) (hq : Fintype.card V + 1 ≤ Fintype.card E)
    (hd : ¬ (Fintype.card V = 2 ∧ ∀ e, G.fst e ≠ G.snd e)) :
    ∃ (x y : V) (f : E) (C : Finset E), x ≠ y ∧ G.Joins f x y ∧ G.Trail x x C ∧ ∀ e ∈ C, G.fst e ≠ y ∧ G.snd e ≠ y := by
  by_cases hl : ∀ e, G.fst e ≠ G.snd e
  · have h3 : 3 ≤ Fintype.card V := by
      by_contra h; exact hd ⟨by omega, hl⟩
    obtain ⟨y, hy⟩ := exists_small_degree hl h3 hq
    set A := univ.filter fun e => G.fst e ≠ y ∧ G.snd e ≠ y
    have hA : ∀ e ∈ A, G.fst e ≠ y ∧ G.snd e ≠ y := fun e he => (mem_filter.1 he).2
    obtain ⟨e, heA, he⟩ := exists_return hA h2 hy
    obtain ⟨C, hC, ht⟩ := (exists_trail he).resolve_left (hl e).symm
    have heC : e ∉ C := fun h => notMem_erase e A (hC h)
    have h4 : G.Trail (G.fst e) (G.fst e) (insert e C) := .cons (Or.inl ⟨rfl, rfl⟩) heC ht
    have h5 : ∀ e' ∈ insert e C, G.fst e' ≠ y ∧ G.snd e' ≠ y := fun e' he' => by
      rcases mem_insert.1 he' with rfl | he'
      · exact hA _ heA
      · exact hA _ (mem_of_mem_erase (hC he'))
    obtain ⟨f, x, y', hx, hy', hf⟩ := hconn.exit (T := G.Touch (insert e C)) h4.touch_left (v := y) (by
      rintro ⟨e', he', h | h⟩
      exacts [(h5 e' he').1 h, (h5 e' he').2 h])
    exact ⟨x, y', f, insert e C, fun h => hy' (h ▸ hx), hf, h4.rotate hx, fun e' he' => ⟨fun h => hy' ⟨e', he', Or.inl h⟩, fun h => hy' ⟨e', he', Or.inr h⟩⟩⟩
  · push Not at hl
    obtain ⟨e, he⟩ := hl
    obtain ⟨v, hv⟩ := Fintype.exists_ne_of_one_lt_card (by omega) (G.fst e)
    obtain ⟨f, x, y, rfl, hy, hf⟩ := hconn.exit (T := fun u => u = G.fst e) rfl hv
    refine ⟨_, y, f, {e}, fun h => hy h.symm, hf, .single (Or.inl ⟨rfl, he.symm⟩), fun e' he' => ?_⟩
    rw [mem_singleton.1 he', ← he]
    exact ⟨fun h => hy h.symm, fun h => hy h.symm⟩

end IsoDos.Multigraph
