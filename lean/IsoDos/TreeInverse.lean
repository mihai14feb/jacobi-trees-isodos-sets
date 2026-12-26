import IsoDos.Induct
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The Green's functions of a finite tree

On a tree the solution of the equations of the Green's functions is the diagonal of the inverse matrix.
-/

open Finset PowerSeries

namespace IsoDos.Multigraph

local notation "𝓢" => PowerSeries ℝ

/-- The conclusion for one tree: `R` is the inverse of the matrix with diagonal `d` and entries `-c e`. -/
def InvSol {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] (G : Multigraph V E) (d : V → 𝓢) (c : E → 𝓢) (u : V → 𝓢) (f : E → 𝓢) : Prop :=
  ∃ R : Matrix V V 𝓢, G.ham d (fun e => -c e) * R = 1 ∧ (∀ v, R v v = u v) ∧ (G.ham d fun e => -c e).det * ∏ v, u v = ∏ e, (1 + f e)

section leaf

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] (G' : Multigraph (Option V) (Option E)) (x : V)

omit [Fintype V] [Fintype E] in
theorem cv_eq_iff {p : Option V} (hp : p ≠ none) (v : V) : p = some v ↔ cv x p = v := by
  cases p with
  | none => exact absurd rfl hp
  | some w => simp

/-- A leaf can be removed. -/
theorem InvSol.leaf (hj : G'.Joins none (some x) none) (hl : ∀ e, G'.fst (some e) ≠ none ∧ G'.snd (some e) ≠ none) {d : Option V → 𝓢}
    {c : Option E → 𝓢} {u : Option V → 𝓢} {f : Option E → 𝓢} (hu : ∀ v, constantCoeff (u v) = 1) (hf : ∀ e, constantCoeff (f e) = 0)
    (h1 : ∀ v, u v * d v = 1 + ∑ e, ((if G'.fst e = v then f e else 0) + if G'.snd e = v then f e else 0))
    (h2 : ∀ e, f e * (1 + f e) = c e ^ 2 * u (G'.fst e) * u (G'.snd e))
    (ih : ∀ d' : V → 𝓢, (∀ v, u (some v) * d' v = 1 + ∑ e, ((if (G'.contract x).fst e = v then f (some e) else 0) +
      if (G'.contract x).snd e = v then f (some e) else 0)) →
      (G'.contract x).InvSol d' (fun e => c (some e)) (fun v => u (some v)) fun e => f (some e)) : G'.InvSol d c u f := by
  have hx1 : u (some x) * (u (some x))⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [hu]; exact one_ne_zero)
  have hy1 : u none * (u none)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [hu]; exact one_ne_zero)
  have hf1 : (1 + f none) * (1 + f none)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [map_add, hf, map_one, add_zero]; exact one_ne_zero)
  have hs : ∀ v : V, ∑ e, ((if G'.fst e = some v then f e else 0) + if G'.snd e = some v then f e else 0) =
      (if v = x then f none else 0) + ∑ e, ((if (G'.contract x).fst e = v then f (some e) else 0) + if (G'.contract x).snd e = v then f (some e) else 0) := fun v => by
    rw [Fintype.sum_option]
    congr 1
    · rcases hj with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4] <;> rcases eq_or_ne v x with h | h
      all_goals first | (rw [h]; simp; done) | (simp [h, h.symm]; done)
    · refine sum_congr rfl fun e _ => ?_
      exact congrArg₂ (· + ·) (if_congr (cv_eq_iff x (hl e).1 v) rfl rfl) (if_congr (cv_eq_iff x (hl e).2 v) rfl rfl)
  have hn : u none * d none = 1 + f none := by
    rw [h1 none, Fintype.sum_option, sum_eq_zero fun e _ => by rw [ite_eq_right (hl e).1, ite_eq_right (hl e).2, add_zero]]
    rcases hj with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4] <;> simp
  have h20 : f none * (1 + f none) = c none ^ 2 * u (some x) * u none := by
    rw [h2]
    rcases hj with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4]
    ring
  set di := (1 + f none)⁻¹ * u none with hdi
  have hd1 : d none * di = 1 := by rw [hdi]; linear_combination (1 + f none)⁻¹ * hn + hf1
  have hfd : f none = c none ^ 2 * u (some x) * di := by rw [hdi]; linear_combination (1 + f none)⁻¹ * h20 - f none * hf1
  obtain ⟨R, hR, hRu, hdet⟩ := ih (fun v => d (some v) - if v = x then c none ^ 2 * di else 0) fun v => by
    have h3 := h1 (some v)
    rw [hs] at h3
    by_cases h : v = x
    · subst h
      simp only [ite_true] at h3 ⊢
      linear_combination h3 + hfd
    · simp only [h, ite_false, sub_zero, zero_add] at h3 ⊢
      exact h3
  set N' := (G'.contract x).ham (fun v => d (some v) - if v = x then c none ^ 2 * di else 0) fun e => -c (some e) with hN'
  set N := G'.ham d fun e => -c e with hN
  -- the entries
  have e1 : ∀ i j : V, N (some i) (some j) = N' i j + if i = x ∧ j = x then c none ^ 2 * di else 0 := fun i j => by
    rw [hN, hN', ham_apply, ham_apply, Fintype.sum_option]
    have h3 : (if G'.fst none = some i ∧ G'.snd none = some j then (1 : 𝓢) else 0) + (if G'.snd none = some i ∧ G'.fst none = some j then 1 else 0) = 0 := by
      rcases hj with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4] <;> simp
    rw [h3, mul_zero, zero_add]
    have h4 : ∀ e, ((if G'.fst (some e) = some i ∧ G'.snd (some e) = some j then (1 : 𝓢) else 0) + if G'.snd (some e) = some i ∧ G'.fst (some e) = some j then 1 else 0) =
        (if (G'.contract x).fst e = i ∧ (G'.contract x).snd e = j then 1 else 0) + if (G'.contract x).snd e = i ∧ (G'.contract x).fst e = j then 1 else 0 := fun e => by
      exact congrArg₂ (· + ·) (if_congr (and_congr (cv_eq_iff x (hl e).1 i) (cv_eq_iff x (hl e).2 j)) rfl rfl)
        (if_congr (and_congr (cv_eq_iff x (hl e).2 i) (cv_eq_iff x (hl e).1 j)) rfl rfl)
    simp only [h4]
    by_cases h5 : i = j
    · subst h5
      by_cases h6 : i = x <;> simp [h6]; ring
    · have h6 : ¬ (i = x ∧ j = x) := fun h => h5 (h.1.trans h.2.symm)
      simp [h5, h6]
  have e2 : ∀ i : V, N (some i) none = if i = x then -c none else 0 := fun i => by
    rw [hN, ham_apply, Fintype.sum_option, sum_eq_zero fun e _ => by simp [(hl e).1, (hl e).2]]
    rcases hj with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4] <;> rcases eq_or_ne i x with h | h
    all_goals first | (rw [h]; simp; done) | (simp [h, h.symm]; done)
  have e3 : ∀ j : V, N none (some j) = if j = x then -c none else 0 := fun j => by rw [hN, ham_symm, ← hN, e2]
  have e4 : N none none = d none := by
    rw [hN, ham_apply, Fintype.sum_option, sum_eq_zero fun e _ => by simp [(hl e).1, (hl e).2]]
    rcases hj with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4] <;> simp
  have hR' : ∀ i j, ∑ k, N' i k * R k j = if i = j then 1 else 0 := fun i j => by
    rw [← Matrix.mul_apply, hR, Matrix.one_apply]
  have hS : ∀ i (φ : V → 𝓢), ∑ k, N (some i) (some k) * φ k = ∑ k, N' i k * φ k + if i = x then c none ^ 2 * di * φ x else 0 := fun i φ => by
    simp only [e1, add_mul, sum_add_distrib]
    congr 1
    by_cases h : i = x <;> simp [h]
  have hS' : ∀ φ : V → 𝓢, ∑ k, N none (some k) * φ k = -c none * φ x := fun φ => by simp [e3]
  let R₂ : Matrix (Option V) (Option V) 𝓢 := Matrix.of fun p q => match p, q with
    | some i, some j => R i j
    | some i, none => R i x * (c none * di)
    | none, some j => c none * di * R x j
    | none, none => di + c none ^ 2 * di ^ 2 * R x x
  refine ⟨R₂, ?_, ?_, ?_⟩
  · ext1 p q
    rw [Matrix.mul_apply, Fintype.sum_option, Matrix.one_apply]
    cases p with
    | none =>
      cases q with
      | none =>
        change N none none * (di + c none ^ 2 * di ^ 2 * R x x) + ∑ k, N none (some k) * (R k x * (c none * di)) = _
        rw [hS', e4]; simp only [ite_true]
        linear_combination (1 + c none ^ 2 * di * R x x) * hd1
      | some j =>
        change N none none * (c none * di * R x j) + ∑ k, N none (some k) * R k j = _
        rw [hS', e4]; simp only [reduceCtorEq, ite_false]
        linear_combination (c none * R x j) * hd1
    | some i =>
      cases q with
      | none =>
        change N (some i) none * (di + c none ^ 2 * di ^ 2 * R x x) + ∑ k, N (some i) (some k) * (R k x * (c none * di)) = _
        rw [hS, e2, sum_congr rfl fun k _ => (mul_assoc _ _ _).symm, ← sum_mul, hR']
        by_cases h : i = x <;> simp [h]; ring
      | some j =>
        change N (some i) none * (c none * di * R x j) + ∑ k, N (some i) (some k) * R k j = _
        rw [hS, e2, hR']
        by_cases h : i = x <;> simp [h]; ring
  · intro v
    cases v with
    | none =>
      change di + c none ^ 2 * di ^ 2 * R x x = u none
      rw [hRu]
      linear_combination (-di) * hfd - di * hn + u none * hd1
    | some v => exact hRu v
  · have h3 : N.det = d none * N'.det := by
      let _ : Invertible (Matrix.of fun (_ _ : Unit) => d none) := ⟨Matrix.of fun _ _ => di, by ext; simp [Matrix.mul_apply, mul_comm di, hd1], by ext; simp [Matrix.mul_apply, hd1]⟩
      rw [← Matrix.det_submatrix_equiv_self (Equiv.optionEquivSumPUnit V).symm N]
      have h4 : N.submatrix (Equiv.optionEquivSumPUnit V).symm (Equiv.optionEquivSumPUnit V).symm =
          Matrix.fromBlocks (Matrix.of fun i j => N (some i) (some j)) (Matrix.of fun i _ => N (some i) none) (Matrix.of fun _ j => N none (some j))
            (Matrix.of fun (_ _ : Unit) => d none) := by
        ext1 p q
        rcases p with i | ⟨⟩ <;> rcases q with j | ⟨⟩ <;> simp [e4]
      rw [h4, Matrix.det_fromBlocks₂₂]
      congr 1
      · simp
      · congr 1
        ext1 i j
        rw [Matrix.sub_apply, Matrix.of_apply, e1, Matrix.mul_apply]
        simp only [Fintype.sum_unique, Matrix.mul_apply, Matrix.of_apply, e2, e3]
        change _ - (if i = x then -c none else 0) * di * (if j = x then -c none else 0) = _
        by_cases h : i = x <;> by_cases h' : j = x <;> simp [h, h']; ring
    rw [Fintype.prod_option, Fintype.prod_option, ← hdet, h3, ← hn]; ring

end leaf

section transfer

variable {V E V' E' : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq V'] [Fintype V'] [Fintype E']

theorem InvSol.of_pull (G : Multigraph V E) (eV : V' ≃ V) (eE : E' ≃ E) {d : V → 𝓢} {c : E → 𝓢} {u : V → 𝓢} {f : E → 𝓢}
    (h : (G.pull eV eE).InvSol (d ∘ eV) (c ∘ eE) (u ∘ eV) (f ∘ eE)) : G.InvSol d c u f := by
  obtain ⟨R, h1, h2, h3⟩ := h
  have h4 : (G.pull eV eE).ham (d ∘ eV) (fun e => -(c ∘ eE) e) = (G.ham d fun e => -c e).submatrix eV eV := by
    ext1 i j
    rw [Matrix.submatrix_apply, ham_apply, ham_apply, ← eE.sum_comp]
    refine congrArg₂ (fun p q : 𝓢 => p + q) ?_ ?_
    · simp
    · refine sum_congr rfl fun e _ => ?_
      simp only [pull, Equiv.symm_apply_eq, Function.comp_apply]
  rw [h4] at h1 h3
  refine ⟨R.submatrix eV.symm eV.symm, ?_, fun v => by rw [Matrix.submatrix_apply, h2]; simp, ?_⟩
  · have h5 := congrArg (fun M => M.submatrix eV.symm eV.symm) h1
    simp only [Matrix.submatrix_one_equiv] at h5
    rw [← h5]
    ext1 i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply]
    rw [← eV.sum_comp]
    simp
  · rw [Matrix.det_submatrix_equiv_self] at h3
    rw [← eV.prod_comp, ← eE.prod_comp]; exact h3

end transfer

/-- A tree with at least two vertices has a leaf. -/
theorem exists_leaf {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] {G : Multigraph V E} (hG : G.Connected) (h2 : 2 ≤ Fintype.card V)
    (hq : Fintype.card V = Fintype.card E + 1) : ∃ (x y : V) (f : E), x ≠ y ∧ G.Joins f x y ∧ ∀ e, e ≠ f → G.fst e ≠ y ∧ G.snd e ≠ y := by
  classical
  obtain ⟨y, hy⟩ : ∃ y, (univ.filter fun e => G.fst e = y).card + (univ.filter fun e => G.snd e = y).card ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have h3 : ∑ y, ((univ.filter fun e => G.fst e = y).card + (univ.filter fun e => G.snd e = y).card) = 2 * Fintype.card E := by
      rw [sum_add_distrib, ← card_eq_sum_card_fiberwise (fun _ _ => mem_univ _), ← card_eq_sum_card_fiberwise (fun _ _ => mem_univ _), card_univ]; ring
    have h4 : ∑ _y : V, 2 ≤ ∑ y, ((univ.filter fun e => G.fst e = y).card + (univ.filter fun e => G.snd e = y).card) := sum_le_sum fun y _ => hcon y
    rw [h3, sum_const, card_univ, smul_eq_mul] at h4
    omega
  obtain ⟨z, hz⟩ := Fintype.exists_ne_of_one_lt_card (by omega) y
  obtain ⟨f, y', x, rfl, hx, hf⟩ := hG.exit (T := fun v => v = y) rfl hz
  refine ⟨x, _, f, hx, hf.symm, fun e he => ?_⟩
  have h5 : ∀ e : E, (G.fst e = y' ∨ G.snd e = y') → e = f := fun e h => by
    have h6 : 1 ≤ (univ.filter fun e => G.fst e = y').card ∨ 1 ≤ (univ.filter fun e => G.snd e = y').card := by
      rcases h with h | h
      · exact Or.inl (card_pos.2 ⟨e, by simp [h]⟩)
      · exact Or.inr (card_pos.2 ⟨e, by simp [h]⟩)
    have h7 : G.fst f = y' ∨ G.snd f = y' := hf.imp And.left And.right
    rcases h with h | h <;> rcases h7 with h7 | h7
    · exact card_le_one.1 (by omega : (univ.filter fun e => G.fst e = y').card ≤ 1) e (by simp [h]) f (by simp [h7])
    · have := card_pos.2 ⟨e, (by simp [h] : e ∈ univ.filter fun e => G.fst e = y')⟩
      have := card_pos.2 ⟨f, (by simp [h7] : f ∈ univ.filter fun e => G.snd e = y')⟩
      omega
    · have := card_pos.2 ⟨f, (by simp [h7] : f ∈ univ.filter fun e => G.fst e = y')⟩
      have := card_pos.2 ⟨e, (by simp [h] : e ∈ univ.filter fun e => G.snd e = y')⟩
      omega
    · exact card_le_one.1 (by omega : (univ.filter fun e => G.snd e = y').card ≤ 1) e (by simp [h]) f (by simp [h7])
  exact ⟨fun h => he (h5 e (Or.inl h)), fun h => he (h5 e (Or.inr h))⟩

theorem tree_inverse_aux (n : ℕ) : ∀ (V : Type*) (E : Type*) [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Multigraph V E),
    Fintype.card V = n + 1 → G.Connected → Fintype.card V = Fintype.card E + 1 → ∀ (d : V → 𝓢) (c : E → 𝓢) (u : V → 𝓢) (f : E → 𝓢),
    (∀ v, constantCoeff (u v) = 1) → (∀ e, constantCoeff (f e) = 0) →
    (∀ v, u v * d v = 1 + ∑ e, ((if G.fst e = v then f e else 0) + if G.snd e = v then f e else 0)) →
    (∀ e, f e * (1 + f e) = c e ^ 2 * u (G.fst e) * u (G.snd e)) → G.InvSol d c u f := by
  induction n with
  | zero =>
    intro V E _ _ _ _ G hn hG hq d c u f hu hf h1 h2
    have : IsEmpty E := Fintype.card_eq_zero_iff.1 (by omega)
    obtain ⟨v, hv⟩ := Fintype.card_eq_one_iff.1 (hn.trans (zero_add 1))
    have h3 := h1 v
    rw [univ_eq_empty, sum_empty, add_zero] at h3
    let _ : Unique V := ⟨⟨v⟩, hv⟩
    have h4 : ∀ i j, G.ham d (fun e => -c e) i j = d v := fun i j => by rw [ham_apply, univ_eq_empty, sum_empty, add_zero, ite_eq_left (Subsingleton.elim _ _), hv i]
    refine ⟨Matrix.of fun _ _ => u v, ?_, fun w => by rw [hv w]; rfl, ?_⟩
    · ext1 i j
      rw [Matrix.mul_apply, Fintype.sum_unique, h4, Matrix.of_apply, mul_comm, h3, Subsingleton.elim i j, Matrix.one_apply_eq]
    · rw [Matrix.det_unique, h4, Fintype.prod_unique, univ_eq_empty, prod_empty, ← h3, mul_comm]; rfl
  | succ n ih =>
    intro V E _ _ _ _ G hn hG hq d c u f hu hf h1 h2
    obtain ⟨x, y, e₀, hxy, he₀, hl⟩ := exists_leaf hG (by omega) hq
    let eV : Option {v // v ≠ y} ≃ V := Equiv.optionSubtypeNe y
    let eE : Option {e // e ≠ e₀} ≃ E := Equiv.optionSubtypeNe e₀
    have hyV : eV.symm y = none := by simp [eV]
    have hfE : eE.symm e₀ = none := by simp [eE]
    have hxV : eV.symm x = some ⟨x, hxy⟩ := by simp [eV, hxy]
    have hj : (G.pull eV eE).Joins none (some ⟨x, hxy⟩) none := by
      have := G.pull_joins eV eE he₀
      rwa [hyV, hfE, hxV] at this
    have hcV : Fintype.card {v // v ≠ y} = n + 1 := by
      have := Fintype.card_congr eV
      rw [Fintype.card_option] at this; omega
    have hcE : Fintype.card {e // e ≠ e₀} + 1 = Fintype.card E := by
      rw [← Fintype.card_congr eE, Fintype.card_option]
    have hl' : ∀ e, (G.pull eV eE).fst (some e) ≠ none ∧ (G.pull eV eE).snd (some e) ≠ none := fun e => by
      have h3 := hl e.1 e.2
      refine ⟨fun h4 => h3.1 (eV.symm.injective ?_), fun h4 => h3.2 (eV.symm.injective ?_)⟩ <;> rw [hyV] <;> simpa [pull, eE] using h4
    refine InvSol.of_pull G eV eE (InvSol.leaf (G.pull eV eE) ⟨x, hxy⟩ hj hl' (fun v => hu _) (fun e => hf _) (fun v => ?_) (fun e => ?_) fun d' h3 => ?_)
    · rw [Function.comp_apply, Function.comp_apply, h1, ← eE.sum_comp]
      refine congrArg _ ?_
      refine sum_congr rfl fun e _ => ?_
      simp only [pull, Equiv.symm_apply_eq, Function.comp_apply]
    · simp only [Function.comp_apply, h2, pull, Equiv.apply_symm_apply]
    · refine ih {v // v ≠ y} {e // e ≠ e₀} ((G.pull eV eE).contract ⟨x, hxy⟩) hcV (G.contract_connected hG eV eE (by simpa [eV, eE] using he₀)) (by omega)
        d' _ _ _ (fun v => hu _) (fun e => hf _) h3 fun e => ?_
      have h4 := h2 (eE (some e))
      have h5 : ∀ p : Option {v // v ≠ y}, p ≠ none → some (cv ⟨x, hxy⟩ p) = p := fun p hp => by cases p with
        | none => exact absurd rfl hp
        | some v => rfl
      simp only [Function.comp_apply, contract_fst, contract_snd, h5 _ (hl' e).1, h5 _ (hl' e).2]
      simp only [pull, Equiv.apply_symm_apply]; exact h4

/-- **The Green's functions of a finite tree.** -/
theorem tree_inverse {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] {G : Multigraph V E} (hG : G.Connected)
    (hq : Fintype.card V = Fintype.card E + 1) {d : V → 𝓢} {c : E → 𝓢} {u : V → 𝓢} {f : E → 𝓢}
    (hu : ∀ v, constantCoeff (u v) = 1) (hf : ∀ e, constantCoeff (f e) = 0)
    (h1 : ∀ v, u v * d v = 1 + ∑ e, ((if G.fst e = v then f e else 0) + if G.snd e = v then f e else 0))
    (h2 : ∀ e, f e * (1 + f e) = c e ^ 2 * u (G.fst e) * u (G.snd e)) : G.InvSol d c u f :=
  tree_inverse_aux (Fintype.card E) V E G hq hG hq d c u f hu hf h1 h2

end IsoDos.Multigraph
