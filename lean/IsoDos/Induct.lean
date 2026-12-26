import IsoDos.Generic
import Mathlib.Logic.Equiv.Option
import Mathlib.Data.Fintype.EquivFin

/-!
# Injectivity for all connected graphs with at least two independent cycles
-/

open Finset

namespace IsoDos.Multigraph

section base

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]

/-- All edges are loops at one vertex. -/
theorem inj_loops (G : Multigraph V E) (h : ∀ u v : V, u = v) : G.Inj 0 1 := fun β α hβα => by
  have hcard : (0 : ℝ) < Fintype.card (E → Bool) := by exact_mod_cast Fintype.card_pos
  have h1 : ∀ s : E → Bool, ∑ v, β v + ∑ e, sg (s e) * (2 * α e) = 0 := fun s => by
    have := hβα s 0
    rw [pow_zero, trace_mul_ham] at this
    rw [← this]
    congr 1
    · exact sum_congr rfl fun v _ => by simp
    · refine sum_congr rfl fun e _ => ?_
      rw [h (G.snd e) (G.fst e), Matrix.one_apply_eq, tw]; ring
  have hα : α = 0 := funext fun e => by
    have h2 : hat {e} (fun s => ∑ v, β v + ∑ e, sg (s e) * (2 * α e)) = 0 := by
      simp only [h1]; exact hat_zero _
    rw [hat_add, hat_const (singleton_nonempty e), hat_lin, zero_add] at h2
    have := (mul_eq_zero.1 h2).resolve_left hcard.ne'
    simpa using this
  refine ⟨funext fun v => ?_, hα⟩
  have h2 := h1 fun _ => true
  rw [hα, Finset.sum_eq_single v (fun u _ hu => absurd (h u v) hu) (fun h => absurd (mem_univ _) h)] at h2
  simpa using h2

/-- Two vertices joined by at least three edges. -/
theorem inj_dipole (G : Multigraph V E) (h2 : Fintype.card V = 2) (hl : ∀ e, G.fst e ≠ G.snd e) (h3 : 3 ≤ Fintype.card E) : ∃ b a, G.Inj b a := by
  have hcard : (0 : ℝ) < Fintype.card (E → Bool) := by exact_mod_cast Fintype.card_pos
  obtain ⟨u, w, huw, huniv⟩ := Finset.card_eq_two.1 (card_univ.trans h2)
  have hV : ∀ v, v = u ∨ v = w := fun v => by simpa [huniv] using mem_univ v
  refine ⟨fun v => if v = u then 0 else 1, 1, fun β α hβα => ?_⟩
  have h0 : β u + β w = 0 := by
    have := hβα (fun _ => true) 0
    rw [pow_zero, trace_mul_ham, huniv, sum_pair huw] at this
    rw [← this]
    simp [hl, fun e => (hl e).symm]
  have hd : ∀ s v, G.ham (fun v => if v = u then (0 : ℝ) else 1) (tw s 1) v v = if v = u then 0 else 1 := fun s v => by
    rw [ham_apply, ite_eq_left rfl, Finset.sum_eq_zero, add_zero]
    intro e _
    have h4 : ¬ (G.fst e = v ∧ G.snd e = v) := fun h => hl e (h.1.trans h.2.symm)
    have h5 : ¬ (G.snd e = v ∧ G.fst e = v) := fun h => hl e (h.2.trans h.1.symm)
    simp [h4, h5]
  have ho : ∀ (s : E → Bool) (v v' : V), v ≠ v' → G.ham (fun v => if v = u then (0 : ℝ) else 1) (tw s 1) v v' = ∑ f, sg (s f) * 1 := fun s v v' hv => by
    rw [ham_apply, ite_eq_right hv, zero_add]
    refine sum_congr rfl fun f _ => ?_
    have hf := hl f
    rcases hV (G.fst f) with h4 | h4 <;> rcases hV (G.snd f) with h5 | h5 <;> rcases hV v with h6 | h6 <;> rcases hV v' with h7 | h7 <;>
      simp_all [tw, huw.symm]
  have h1 : ∀ s : E → Bool, β w + ∑ e, sg (s e) * (2 * α e * ∑ f, sg (s f) * 1) = 0 := fun s => by
    have := hβα s 1
    rw [pow_one, trace_mul_ham, huniv, sum_pair huw, hd, hd] at this
    rw [← this]
    congr 1
    · simp [huw.symm]
    · refine sum_congr rfl fun e _ => ?_
      rw [ho s _ _ (hl e), ho s _ _ (hl e).symm, tw]; ring
  have hdeg : Deg 1 fun s : E → Bool => ∑ f, sg (s f) * 1 := Deg.sum _ fun f _ => (deg_const 0 _).sg f
  have hs : ∀ e f, e ≠ f → α e + α f = 0 := fun e f hef => by
    have h4 : hat {e, f} (fun s => β w + ∑ e, sg (s e) * (2 * α e * ∑ f, sg (s f) * 1)) = 0 := by
      simp only [h1]; exact hat_zero _
    have h5 : symmDiff ({e, f} : Finset E) {e} = {f} := symmDiff_insert_self (by simpa using hef)
    have h6 : symmDiff ({e, f} : Finset E) {f} = {e} := by
      rw [pair_comm]; exact symmDiff_insert_self (by simpa using hef.symm)
    rw [hat_add, hat_const (insert_nonempty _ _), zero_add, hat_sum, ← Finset.sum_subset (subset_univ {e, f}), sum_pair hef, hat_sg, hat_sg, h5, h6,
      hat_mul, hat_mul, hat_lin, hat_lin] at h4
    · have : (2 * Fintype.card (E → Bool) : ℝ) * (α e + α f) = 0 := by linear_combination h4
      exact (mul_eq_zero.1 this).resolve_left (by positivity)
    · intro g _ hg
      rw [hat_sg, hat_mul, hdeg, mul_zero]
      have : insert g ({e, f} : Finset E) ⊆ symmDiff {e, f} {g} := fun y hy => by
        rcases mem_insert.1 hy with rfl | hy
        · exact mem_symmDiff.2 (Or.inr ⟨mem_singleton_self _, hg⟩)
        · exact mem_symmDiff.2 (Or.inl ⟨hy, fun h => hg (mem_singleton.1 h ▸ hy)⟩)
      have := card_le_card this
      rw [card_insert_of_notMem hg, card_pair hef] at this; omega
  obtain ⟨e, f, g, hef, heg, hfg⟩ := Fintype.two_lt_card_iff.1 (show 2 < Fintype.card E by omega)
  have he : α e = 0 := by linarith [hs e f hef, hs e g heg, hs f g hfg]
  have hα : α = 0 := funext fun e' => by
    by_cases h : e = e'
    · rw [← h]; exact he
    · have := hs e e' h
      rw [he, zero_add] at this; exact this
  have hw : β w = 0 := by simpa [hα] using h1 fun _ => true
  refine ⟨funext fun v => ?_, hα⟩
  rcases hV v with rfl | rfl
  · rw [hw, add_zero] at h0; exact h0
  · exact hw

end base

section transfer

variable {V E V' E' : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq V'] [Fintype V'] [Fintype E']

/-- The same graph with other names. -/
def pull (G : Multigraph V E) (eV : V' ≃ V) (eE : E' ≃ E) : Multigraph V' E' := ⟨fun e => eV.symm (G.fst (eE e)), fun e => eV.symm (G.snd (eE e))⟩

omit [Fintype V] [Fintype V'] in
theorem pull_ham (G : Multigraph V E) (eV : V' ≃ V) (eE : E' ≃ E) (b : V → ℝ) (a : E → ℝ) :
    (G.pull eV eE).ham (b ∘ eV) (a ∘ eE) = (G.ham b a).submatrix eV eV := by
  ext i j
  rw [Matrix.submatrix_apply, ham_apply, ham_apply, ← eE.sum_comp]
  congr 1
  · simp
  · refine sum_congr rfl fun e _ => ?_
    simp only [pull, Equiv.symm_apply_eq, Function.comp_apply]

theorem Inj.of_pull (G : Multigraph V E) (eV : V' ≃ V) (eE : E' ≃ E) {b : V' → ℝ} {a : E' → ℝ} (h : (G.pull eV eE).Inj b a) :
    G.Inj (b ∘ eV.symm) (a ∘ eE.symm) := fun β α hβα => by
  have h1 := h (β ∘ eV) (α ∘ eE) fun s k => by
    have h2 := hβα (s ∘ eE.symm) k
    have e1 : (G.pull eV eE).ham b (tw s a) = (G.ham (b ∘ eV.symm) (tw (s ∘ eE.symm) (a ∘ eE.symm))).submatrix eV eV := by
      rw [← pull_ham G eV eE]; congr 1
      · funext v; simp
      · funext e; simp [tw]
    have e2 : (G.pull eV eE).ham (β ∘ eV) (tw s (α ∘ eE)) = (G.ham β (tw (s ∘ eE.symm) α)).submatrix eV eV := by
      rw [← pull_ham G eV eE]; congr 1
      funext e; simp [tw]
    have e3 : ∀ (M : Matrix V V ℝ) (k : ℕ), M.submatrix eV eV ^ k = (M ^ k).submatrix eV eV := fun M k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, Matrix.submatrix_mul_equiv, pow_succ]
    rw [e1, e2, e3, Matrix.submatrix_mul_equiv, ← h2]
    exact eV.sum_comp fun i => (G.ham (b ∘ eV.symm) (tw (s ∘ eE.symm) (a ∘ eE.symm)) ^ k * G.ham β (tw (s ∘ eE.symm) α)) i i
  exact ⟨funext fun v => by simpa using congrFun h1.1 (eV.symm v), funext fun e => by simpa using congrFun h1.2 (eE.symm e)⟩

omit [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq V'] [Fintype V'] [Fintype E'] in
theorem pull_joins (G : Multigraph V E) (eV : V' ≃ V) (eE : E' ≃ E) {e : E} {u v : V} (h : G.Joins e u v) :
    (G.pull eV eE).Joins (eE.symm e) (eV.symm u) (eV.symm v) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by simp [pull, h1], by simp [pull, h2]⟩
  · exact Or.inr ⟨by simp [pull, h1], by simp [pull, h2]⟩

omit [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq V'] [Fintype V'] [Fintype E'] in
theorem pull_trail [DecidableEq E] [DecidableEq E'] (G : Multigraph V E) (eV : V' ≃ V) (eE : E' ≃ E) {u v : V} {C : Finset E} (h : G.Trail u v C) :
    (G.pull eV eE).Trail (eV.symm u) (eV.symm v) (C.map eE.symm.toEmbedding) := by
  induction h with
  | single he => rw [map_singleton]; exact .single (G.pull_joins eV eE he)
  | cons he heC _ ih =>
    rw [map_insert]
    exact .cons (G.pull_joins eV eE he) (by simpa using heC) ih

end transfer

/-- The contraction of a connected graph is connected. -/
theorem contract_connected {V E V' E' : Type*} (G : Multigraph V E) (hG : G.Connected) (eV : Option V' ≃ V) (eE : Option E' ≃ E) {x : V'}
    (hj : G.Joins (eE none) (eV (some x)) (eV none)) : ((G.pull eV eE).contract x).Connected := fun u v => by
  have h1 : ∀ w : V', w = cv x (eV.symm (eV (some w))) := fun w => by simp
  rw [h1 u, h1 v]
  refine Relation.ReflTransGen.lift' (fun w => cv x (eV.symm w)) ?_ _ _ (hG (eV (some u)) (eV (some v)))
  rintro c d ⟨e, he⟩
  obtain ⟨e', rfl⟩ := eE.surjective e
  cases e' with
  | none =>
    have h2 : cv x (eV.symm c) = x ∧ cv x (eV.symm d) = x := by
      rcases hj with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rcases he with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;>
        rw [← h4, ← h5, h2, h3] <;> simp
    change Relation.ReflTransGen _ (cv x (eV.symm c)) (cv x (eV.symm d))
    rw [h2.1, h2.2]
  | some e' =>
    refine .single ⟨e', ?_⟩
    rcases he with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact Or.inl ⟨by simp [pull, h4], by simp [pull, h5]⟩
    · exact Or.inr ⟨by simp [pull, h4], by simp [pull, h5]⟩

theorem exists_inj_aux (n : ℕ) : ∀ (V : Type*) (E : Type*) [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Multigraph V E),
    Fintype.card V = n → G.Connected → Fintype.card V + 1 ≤ Fintype.card E → ∃ b a, G.Inj b a := by
  induction n with
  | zero =>
    intro V E _ _ _ _ G hn hG hq
    obtain ⟨e⟩ := Fintype.card_pos_iff.1 (show 0 < Fintype.card E by omega)
    exact ((Fintype.card_eq_zero_iff.1 hn).false (G.fst e)).elim
  | succ n ih =>
    intro V E _ _ _ _ G hn hG hq
    by_cases h1 : Fintype.card V = 1
    · obtain ⟨v, hv⟩ := Fintype.card_eq_one_iff.1 h1
      exact ⟨0, 1, G.inj_loops fun u w => (hv u).trans (hv w).symm⟩
    by_cases h2 : Fintype.card V = 2 ∧ ∀ e, G.fst e ≠ G.snd e
    · exact G.inj_dipole h2.1 h2.2 (by omega)
    obtain ⟨x, y, f, C, hxy, hf, hC, hCy⟩ := G.exists_contractible hG (by omega) hq h2
    let eV : Option {v // v ≠ y} ≃ V := Equiv.optionSubtypeNe y
    let eE : Option {e // e ≠ f} ≃ E := Equiv.optionSubtypeNe f
    have hyV : eV.symm y = none := by simp [eV]
    have hfE : eE.symm f = none := by simp [eE]
    have hxV : eV.symm x = some ⟨x, hxy⟩ := by simp [eV, hxy]
    have hj : (G.pull eV eE).Joins none (some ⟨x, hxy⟩) none := by
      have := G.pull_joins eV eE hf
      rwa [hyV, hfE, hxV] at this
    have ht : (G.pull eV eE).Trail (some ⟨x, hxy⟩) (some ⟨x, hxy⟩) (C.map eE.symm.toEmbedding) := by
      have := G.pull_trail eV eE hC
      rwa [hxV] at this
    have hcV : Fintype.card {v // v ≠ y} = n := by
      have := Fintype.card_congr eV
      rw [Fintype.card_option] at this; omega
    have hcE : Fintype.card {e // e ≠ f} + 1 = Fintype.card E := by
      rw [← Fintype.card_congr eE, Fintype.card_option]
    obtain ⟨b, a, hba⟩ := ih {v // v ≠ y} {e // e ≠ f} ((G.pull eV eE).contract ⟨x, hxy⟩) hcV
      (G.contract_connected hG eV eE (by simpa [eV, eE] using hf)) (by omega)
    obtain ⟨b, a, hb, ha, hba⟩ := hba.exists_pos
    obtain ⟨b', a', h⟩ := inj_of_contract (G.pull eV eE) ⟨x, hxy⟩ hj ht (fun e he => by
      obtain ⟨e', he', rfl⟩ := mem_map.1 he
      have h3 := hCy e' he'
      refine ⟨fun h4 => h3.1 (eV.symm.injective ?_), fun h4 => h3.2 (eV.symm.injective ?_)⟩
      · rw [hyV]; simpa [pull] using h4
      · rw [hyV]; simpa [pull] using h4) hb ha hba
    exact ⟨_, _, h.of_pull⟩

/-- **Generic injectivity.** For a connected graph with at least `card V + 1` edges, the condition `Inj` holds outside the zero set of a nonzero
polynomial. -/
theorem exists_inj {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Multigraph V E) (hG : G.Connected)
    (hq : Fintype.card V + 1 ≤ Fintype.card E) : ∃ P : MvPolynomial (V ⊕ E) ℝ, P ≠ 0 ∧ ∀ b a, MvPolynomial.eval (Sum.elim b a) P ≠ 0 → G.Inj b a := by
  obtain ⟨b, a, h⟩ := exists_inj_aux _ V E G rfl hG hq
  exact h.generic

end IsoDos.Multigraph
