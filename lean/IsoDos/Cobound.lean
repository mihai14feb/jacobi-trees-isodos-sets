import IsoDos.TrailCoeff
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Signs that are removed by a change of signs at the vertices
-/

open Finset Module

namespace IsoDos.Multigraph

variable {V E : Type*} (G : Multigraph V E)

/-- The coboundary map modulo two. -/
def cob : (V → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2) where
  toFun η e := η (G.fst e) + η (G.snd e)
  map_add' η η' := by funext e; simp only [Pi.add_apply]; ring
  map_smul' r η := by funext e; simp [mul_add]

theorem cob_apply (η : V → ZMod 2) (e : E) : G.cob η e = η (G.fst e) + η (G.snd e) := rfl

theorem zmod_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
theorem zmod_add_self : ∀ x : ZMod 2, x + x = 0 := by decide
theorem zmod_eq_of_add : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide

variable {G}

theorem cob_joins {e : E} {u v : V} (h : G.Joins e u v) (η : V → ZMod 2) : G.cob η e = η u + η v := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [cob_apply, h1, h2]
  exact add_comm _ _

theorem const_of_cob (hG : G.Connected) {η : V → ZMod 2} (h : ∀ e, G.cob η e = 0) (u v : V) : η u = η v := by
  induction hG u v with
  | refl => rfl
  | tail _ hbc ih =>
    obtain ⟨e, he⟩ := hbc
    rw [ih]
    exact zmod_eq_of_add _ _ (by rw [← cob_joins he, h])

theorem finrank_cob [Fintype V] [Fintype E] (hG : G.Connected) (v₀ : V) : finrank (ZMod 2) (LinearMap.range G.cob) + 1 = Fintype.card V := by
  have h1 : finrank (ZMod 2) (LinearMap.ker G.cob) = 1 := by
    refine finrank_eq_one (⟨fun _ => 1, by rw [LinearMap.mem_ker]; funext e; exact zmod_add_self 1⟩ : LinearMap.ker G.cob) (fun h => ?_) fun w => ⟨w.1 v₀, ?_⟩
    · have := congrFun (congrArg Subtype.val h) v₀
      exact one_ne_zero this
    · refine Subtype.ext (funext fun v => ?_)
      have := const_of_cob hG (η := w.1) (fun e => congrFun (LinearMap.mem_ker.1 w.2) e) v₀ v
      simpa using this
  have h2 := G.cob.finrank_range_add_finrank_ker
  rw [h1, Module.finrank_fintype_fun_eq_card] at h2
  exact h2

/-- On a tree every choice of signs comes from the vertices. -/
theorem cob_surjective [Fintype V] [Fintype E] (hG : G.Connected) (hq : Fintype.card V = Fintype.card E + 1) : Function.Surjective G.cob := by
  obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have h1 := finrank_cob hG v₀
  refine LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq ?_)
  rw [Module.finrank_fintype_fun_eq_card]; omega

variable (G) in
/-- The graph without the edge `e₀`. -/
def delete (e₀ : E) : Multigraph V {e // e ≠ e₀} := ⟨fun e => G.fst e, fun e => G.snd e⟩

variable [DecidableEq E]

/-- An edge is a bridge if and only if the change of its sign comes from the vertices. -/
theorem delete_connected (hG : G.Connected) (e₀ : E) : (G.delete e₀).Connected ↔ Pi.single e₀ 1 ∉ LinearMap.range G.cob := by
  classical
  constructor
  · rintro h ⟨η, hη⟩
    have h1 := const_of_cob h (η := η) (fun e => by
      have := congrFun hη e.1
      rwa [Pi.single_eq_of_ne e.2] at this)
    have h2 := congrFun hη e₀
    rw [Pi.single_eq_same, cob_apply, h1 (G.fst e₀) (G.snd e₀), zmod_add_self] at h2
    exact zero_ne_one h2
  · intro h u v
    by_contra hcon
    refine h ⟨fun w => if Relation.ReflTransGen (fun a b => ∃ e, (G.delete e₀).Joins e a b) u w then 1 else 0, ?_⟩
    set η : V → ZMod 2 := fun w => if Relation.ReflTransGen (fun a b => ∃ e, (G.delete e₀).Joins e a b) u w then 1 else 0 with hη
    have h1 : ∀ e, e ≠ e₀ → G.cob η e = 0 := fun e he => by
      have h2 : Relation.ReflTransGen (fun a b => ∃ e, (G.delete e₀).Joins e a b) u (G.fst e) ↔
          Relation.ReflTransGen (fun a b => ∃ e, (G.delete e₀).Joins e a b) u (G.snd e) :=
        ⟨fun h => h.tail ⟨⟨e, he⟩, Or.inl ⟨rfl, rfl⟩⟩, fun h => h.tail ⟨⟨e, he⟩, Or.inr ⟨rfl, rfl⟩⟩⟩
      rw [cob_apply, hη]
      simp only [h2]
      exact zmod_add_self _
    funext e
    by_cases he : e = e₀
    · subst he
      rw [Pi.single_eq_same]
      refine (zmod_cases _).resolve_left fun h0 => ?_
      have h3 := const_of_cob hG (η := η) (fun e' => if h4 : e' = e then h4 ▸ h0 else h1 e' h4) u v
      simp only [hη] at h3
      rw [ite_eq_left .refl, ite_eq_right hcon] at h3
      exact one_ne_zero h3
    · rw [Pi.single_eq_of_ne he, h1 e he]

theorem Trail.sum_cob {u w : V} {C : Finset E} (h : G.Trail u w C) (η : V → ZMod 2) : ∑ e ∈ C, G.cob η e = η u + η w := by
  induction h with
  | single he => rw [sum_singleton, cob_joins he]
  | @cons e u v w C he heC _ ih =>
    rw [sum_insert heC, ih, cob_joins he]
    linear_combination zmod_add_self (η v)

theorem Trail.nonempty {u w : V} {C : Finset E} (h : G.Trail u w C) : C.Nonempty := by
  cases h with
  | single _ => exact singleton_nonempty _
  | cons _ _ _ => exact insert_nonempty _ _

variable [Fintype V] [Fintype E]

/-- For a graph with one cycle the signs that come from the vertices are those with an even number of changes on the cycle. -/
theorem mem_range_cob (hG : G.Connected) (hq : Fintype.card E = Fintype.card V) {v : V} {C : Finset E} (h : G.Trail v v C) (x : E → ZMod 2) :
    x ∈ LinearMap.range G.cob ↔ ∑ e ∈ C, x e = 0 := by
  let χ : (E → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ∑ e ∈ C, LinearMap.proj e
  have hχ : ∀ x, χ x = ∑ e ∈ C, x e := fun x => by simp [χ, LinearMap.sum_apply]
  have h1 : LinearMap.range G.cob ≤ LinearMap.ker χ := by
    rintro _ ⟨η, rfl⟩
    rw [LinearMap.mem_ker, hχ, h.sum_cob, zmod_add_self]
  have h2 := finrank_cob hG v
  have h3 := χ.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at h3
  obtain ⟨e₀, he₀⟩ := h.nonempty
  have h4 : LinearMap.range χ = ⊤ := LinearMap.range_eq_top.2 fun y => ⟨Pi.single e₀ y, by rw [hχ, sum_pi_single', ite_eq_left he₀]⟩
  rw [h4, finrank_top, finrank_self] at h3
  rw [Submodule.eq_of_le_of_finrank_eq h1 (by omega), LinearMap.mem_ker, hχ]

/-- The edges of the cycle are the edges that are not bridges. -/
theorem mem_cycle_iff (hG : G.Connected) (hq : Fintype.card E = Fintype.card V) {v : V} {C : Finset E} (h : G.Trail v v C) (e : E) :
    e ∈ C ↔ (G.delete e).Connected := by
  rw [delete_connected hG, mem_range_cob hG hq h, sum_pi_single']
  by_cases he : e ∈ C <;> simp [he]

omit [Fintype V] in
theorem exists_trail_of_delete {e₀ : E} (h : (G.delete e₀).Connected) : ∃ C, e₀ ∈ C ∧ G.Trail (G.fst e₀) (G.fst e₀) C := by
  have h1 : ∀ v, Relation.ReflTransGen (fun a b => ∃ e ∈ univ.erase e₀, G.Joins e a b) (G.snd e₀) v := fun v => by
    induction h (G.snd e₀) v with
    | refl => exact .refl
    | tail _ hbc ih =>
      obtain ⟨e, he⟩ := hbc
      exact ih.tail ⟨e.1, mem_erase.2 ⟨e.2, mem_univ _⟩, he⟩
  rcases exists_trail (h1 (G.fst e₀)) with h2 | ⟨C, hC, ht⟩
  · exact ⟨{e₀}, mem_singleton_self _, .single (Or.inl ⟨rfl, h2⟩)⟩
  · exact ⟨insert e₀ C, mem_insert_self _ _, .cons (Or.inl ⟨rfl, rfl⟩) (fun h => notMem_erase e₀ univ (hC h)) ht⟩

/-- A connected graph with as many edges as vertices has an edge that is not a bridge. -/
theorem exists_delete_connected (hG : G.Connected) (hq : Fintype.card E = Fintype.card V) (v₀ : V) : ∃ e₀, (G.delete e₀).Connected := by
  by_contra hcon
  push Not at hcon
  have h1 : LinearMap.range G.cob = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [← univ_sum_single x]
    refine Submodule.sum_mem _ fun e _ => ?_
    have h2 := not_not.1 (mt (delete_connected hG e).2 (hcon e))
    have h3 : (Pi.single e (x e) : E → ZMod 2) = x e • Pi.single e 1 := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [h3]
    exact Submodule.smul_mem _ _ h2
  have h2 := finrank_cob hG v₀
  rw [h1, finrank_top, Module.finrank_fintype_fun_eq_card] at h2
  omega

/-! ### The signs -/

/-- The sign of an element of `ZMod 2`. -/
def sgz (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

theorem sgz_add (x y : ZMod 2) : sgz (x + y) = sgz x * sgz y := by
  rcases zmod_cases x with rfl | rfl <;> rcases zmod_cases y with rfl | rfl <;> simp [sgz, zmod_add_self]

theorem sgz_mul_self (x : ZMod 2) : sgz x * sgz x = 1 := by rw [← sgz_add, zmod_add_self]; simp [sgz]

/-- The element of `ZMod 2` that belongs to a sign. -/
def zs (s : Bool) : ZMod 2 := if s then 0 else 1

theorem sgz_zs (s : Bool) : sgz (zs s) = sg s := by cases s <;> simp [sgz, zs, sg]

variable [DecidableEq V]

theorem gauge_ham (η : V → ZMod 2) (b : V → ℝ) (a : E → ℝ) :
    G.ham b (fun e => sgz (G.cob η e) * a e) = Matrix.diagonal (fun v => sgz (η v)) * G.ham b a * Matrix.diagonal fun v => sgz (η v) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, ham_apply, ham_apply, mul_add, add_mul, mul_sum, sum_mul]
  congr 1
  · by_cases h : i = j
    · subst h; simp only [ite_true]; linear_combination (-b i) * sgz_mul_self (η i)
    · simp [h]
  · refine sum_congr rfl fun e _ => ?_
    rw [cob_apply, sgz_add]
    by_cases h1 : G.fst e = i ∧ G.snd e = j <;> by_cases h2 : G.snd e = i ∧ G.fst e = j
    · rw [ite_eq_left h1, ite_eq_left h2, ← h1.1, ← h1.2]; ring
    · rw [ite_eq_left h1, ite_eq_right h2, ← h1.1, ← h1.2]; ring
    · rw [ite_eq_right h1, ite_eq_left h2, ← h2.1, ← h2.2]; ring
    · rw [ite_eq_right h1, ite_eq_right h2]; ring

/-- Signs that come from the vertices do not change the traces. -/
theorem gauge_trace (η : V → ZMod 2) (b : V → ℝ) (a : E → ℝ) (β : V → ℝ) (α : E → ℝ) (k : ℕ) :
    Matrix.trace (G.ham b (fun e => sgz (G.cob η e) * a e) ^ k * G.ham β fun e => sgz (G.cob η e) * α e) =
      Matrix.trace (G.ham b a ^ k * G.ham β α) := by
  have h1 : Matrix.diagonal (fun v => sgz (η v)) * Matrix.diagonal (fun v => sgz (η v)) = (1 : Matrix V V ℝ) := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext v; exact sgz_mul_self _
  rw [gauge_ham, gauge_ham]
  set T := Matrix.diagonal fun v => sgz (η v)
  have h2 : ∀ k, (T * G.ham b a * T) ^ k = T * G.ham b a ^ k * T := fun k => by
    induction k with
    | zero => rw [pow_zero, pow_zero, mul_one, h1]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc T * G.ham b a ^ k * T * (T * G.ham b a * T) = T * G.ham b a ^ k * (T * T) * G.ham b a * T := by simp only [mul_assoc]
        _ = _ := by rw [h1, mul_one]; simp only [mul_assoc]
  rw [h2, show T * G.ham b a ^ k * T * (T * G.ham β α * T) = T * (G.ham b a ^ k * (T * T) * G.ham β α * T) by simp only [mul_assoc], h1, mul_one,
    Matrix.trace_mul_comm, mul_assoc, h1, mul_one]

end IsoDos.Multigraph
