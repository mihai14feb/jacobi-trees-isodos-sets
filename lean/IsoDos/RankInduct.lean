import IsoDos.KerDim
import IsoDos.Cobound
import IsoDos.TreeInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The generic dimension of the kernel for trees and for graphs with one cycle
-/

open Finset Module

namespace IsoDos.Multigraph

section generic

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]

open MvPolynomial in
/-- **Genericity.** The dimension of the kernel at almost all points is at most the dimension at a given point. -/
theorem kerS_generic (G : Multigraph V E) {b₀ : V → ℝ} {a₀ : E → ℝ} {d : ℕ} (h : finrank ℝ (G.kerS b₀ a₀) ≤ d) :
    ∃ P : MvPolynomial (V ⊕ E) ℝ, P ≠ 0 ∧ ∀ b a, eval (Sum.elim b a) P ≠ 0 → finrank ℝ (G.kerS b a) ≤ d := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (G.kerS b₀ a₀).subtype (Submodule.ker_subtype _)
  let S := LinearEquiv.sumArrowLequivProdArrow V E ℝ ℝ
  let B := finBasis ℝ (G.kerS b₀ a₀)
  let N : (V ⊕ E → ℝ) →ₗ[ℝ] (Fin (finrank ℝ (G.kerS b₀ a₀)) → ℝ) := ((B.equivFun : _ →ₗ[ℝ] _).comp g).comp (S : _ →ₗ[ℝ] _)
  have hN : ∀ u i, ∑ j, LinearMap.toMatrix' N i j * u j = N u i := fun u i => congrFun (LinearMap.toMatrix'_mulVec N u) i
  have hS : ∀ u : V ⊕ E → ℝ, Sum.elim (S u).1 (S u).2 = u := fun u => funext fun i => by cases i <;> rfl
  obtain ⟨f, hf⟩ := exists_basis_rows (I := ((E → Bool) × ℕ) ⊕ Fin (finrank ℝ (G.kerS b₀ a₀)))
    (Sum.elim (fun i j => G.cf (fun e => sg (i.1 e)) b₀ a₀ i.2 j) fun i j => LinearMap.toMatrix' N i j) fun u hu => by
    have h1 : S u ∈ G.kerS b₀ a₀ := fun s k => by
      rw [trace_eq_cf, hS]; exact hu (.inl (s, k))
    have h2 : N u = 0 := funext fun i => by rw [← hN]; exact hu (.inr i)
    have h3 : g (S u) = 0 := (map_eq_zero_iff _ B.equivFun.injective).1 h2
    have h4 : g (S u) = ⟨S u, h1⟩ := LinearMap.congr_fun hg ⟨S u, h1⟩
    rw [h4] at h3
    exact (map_eq_zero_iff _ S.injective).1 (congrArg Subtype.val h3)
  let M : Matrix (V ⊕ E) (V ⊕ E) (MvPolynomial (V ⊕ E) ℝ) := Matrix.of fun i j =>
    (f i).elim (fun i => G.cf (fun e => C (sg (i.1 e))) (fun v => X (.inl v)) (fun e => X (.inr e)) i.2 j) fun i => C (LinearMap.toMatrix' N i j)
  have hM : ∀ b a, eval (Sum.elim b a) M.det =
      (Matrix.of fun i j => (f i).elim (fun i => G.cf (fun e => sg (i.1 e)) b a i.2 j) fun i => LinearMap.toMatrix' N i j).det := fun b a => by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.of_apply]
    rcases f i with i | i
    · simp only [Sum.elim_inl]; rw [map_cf]; simp
    · simp
  refine ⟨M.det, fun h0 => hf ?_, fun b a hP => ?_⟩
  · have h1 := hM b₀ a₀
    rw [h0, map_zero] at h1
    rw [h1]
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    rcases f i with i | i <;> rfl
  · rw [hM] at hP
    let R : G.kerS b a →ₗ[ℝ] (Fin (finrank ℝ (G.kerS b₀ a₀)) → ℝ) := (N.comp (S.symm : _ →ₗ[ℝ] _)).comp (G.kerS b a).subtype
    have hR : Function.Injective R := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro u hu
      have h1 := Matrix.eq_zero_of_mulVec_eq_zero hP (v := S.symm u.1) (funext fun i => by
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
        rcases f i with i | i
        · have h2 := u.2 i.1 i.2
          rw [trace_eq_cf] at h2
          have h3 := hS (S.symm u.1)
          rw [LinearEquiv.apply_symm_apply] at h3
          rw [h3] at h2
          exact h2
        · exact (hN _ i).trans (congrFun hu i))
      exact Subtype.ext ((map_eq_zero_iff _ S.symm.injective).1 h1)
    have h2 := LinearMap.finrank_le_finrank_of_injective hR
    rw [Module.finrank_fin_fun] at h2
    exact h2.trans h

theorem kerS_exists_pos (G : Multigraph V E) {b₀ : V → ℝ} {a₀ : E → ℝ} {d : ℕ} (h : finrank ℝ (G.kerS b₀ a₀) ≤ d) :
    ∃ b a, (∀ v, 0 ≤ b v) ∧ (∀ e, 0 < a e) ∧ finrank ℝ (G.kerS b a) ≤ d := by
  obtain ⟨P, hP, h1⟩ := G.kerS_generic h
  by_contra hcon
  push Not at hcon
  refine hP (MvPolynomial.funext_set (fun _ => Set.Ioi (0 : ℝ)) (fun _ => Set.Ioi_infinite _) fun x hx => ?_)
  rw [map_zero]
  by_contra hne
  have h2 : (Sum.elim (fun v => x (.inl v)) fun e => x (.inr e)) = x := by funext s; cases s <;> rfl
  exact absurd (h1 _ _ (by rw [h2]; exact hne)) (not_le.2 (hcon (fun v => x (.inl v)) (fun e => x (.inr e))
    (fun v => (hx (.inl v) (Set.mem_univ _)).le) fun e => hx (.inr e) (Set.mem_univ _)))

variable {V' E' : Type*} [DecidableEq V'] [Fintype V'] [Fintype E']

theorem finrank_kerS_pull (G : Multigraph V E) (eV : V' ≃ V) (eE : E' ≃ E) (b : V' → ℝ) (a : E' → ℝ) :
    finrank ℝ (G.kerS (b ∘ eV.symm) (a ∘ eE.symm)) ≤ finrank ℝ ((G.pull eV eE).kerS b a) := by
  let R : ((V → ℝ) × (E → ℝ)) →ₗ[ℝ] ((V' → ℝ) × (E' → ℝ)) := (LinearMap.funLeft ℝ ℝ eV).prodMap (LinearMap.funLeft ℝ ℝ eE)
  have hR : ∀ u ∈ G.kerS (b ∘ eV.symm) (a ∘ eE.symm), R u ∈ (G.pull eV eE).kerS b a := by
    rintro ⟨β, α⟩ h s k
    have h2 := h (s ∘ eE.symm) k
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
    change Matrix.trace ((G.pull eV eE).ham b (tw s a) ^ k * (G.pull eV eE).ham (β ∘ eV) (tw s (α ∘ eE))) = 0
    rw [e1, e2, e3, Matrix.submatrix_mul_equiv, ← h2]
    exact eV.sum_comp fun i => (G.ham (b ∘ eV.symm) (tw (s ∘ eE.symm) (a ∘ eE.symm)) ^ k * G.ham β (tw (s ∘ eE.symm) α)) i i
  refine LinearMap.finrank_le_finrank_of_injective (f := R.restrict hR) ?_
  rintro ⟨⟨β, α⟩, h⟩ ⟨⟨β', α'⟩, h'⟩ huv
  have h1 : ((β ∘ eV, α ∘ eE) : (V' → ℝ) × (E' → ℝ)) = (β' ∘ eV, α' ∘ eE) := congrArg Subtype.val huv
  rw [Prod.mk.injEq] at h1
  exact Subtype.ext (Prod.ext (eV.surjective.injective_comp_right h1.1) (eE.surjective.injective_comp_right h1.2))

end generic

section step

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] {G : Multigraph V E}

/-- The graph in which the edge `f` is contracted and the vertex `y` is removed. -/
def contractAt (G : Multigraph V E) {x y : V} (hxy : x ≠ y) (f : E) : Multigraph {v // v ≠ y} {e // e ≠ f} :=
  (G.pull (Equiv.optionSubtypeNe y) (Equiv.optionSubtypeNe f)).contract ⟨x, hxy⟩

variable {x y : V} (hxy : x ≠ y) {f : E} (hf : G.Joins f x y)

include hf

omit [Fintype V] [Fintype E] in
theorem pull_joins_at : (G.pull (Equiv.optionSubtypeNe y) (Equiv.optionSubtypeNe f)).Joins none (some ⟨x, hxy⟩) none := by
  have := G.pull_joins (Equiv.optionSubtypeNe y) (Equiv.optionSubtypeNe f) hf
  rwa [show (Equiv.optionSubtypeNe y).symm y = none by simp, show (Equiv.optionSubtypeNe f).symm f = none by simp,
    show (Equiv.optionSubtypeNe y).symm x = some ⟨x, hxy⟩ by simp [hxy]] at this

omit [Fintype V] [Fintype E] in
theorem contractAt_connected (hG : G.Connected) : (G.contractAt hxy f).Connected :=
  G.contract_connected hG _ _ (by simpa using hf)

theorem step_succ {d : ℕ} (h : ∃ b a, finrank ℝ ((G.contractAt hxy f).kerS b a) ≤ d) : ∃ b a, finrank ℝ (G.kerS b a) ≤ d + 1 := by
  obtain ⟨b, a, h⟩ := h
  obtain ⟨b', a', h'⟩ := finrank_kerS_contract _ _ (pull_joins_at hxy hf) b a
  exact ⟨_, _, (G.finrank_kerS_pull _ _ b' a').trans (h'.trans ((finrank_ker_L0_le_succ _ _ b a).trans (Nat.succ_le_succ h)))⟩

/-- If there is a loop at `x`, then the dimension does not increase. -/
theorem step_loop {e₀ : E} (he₀ : G.Joins e₀ x x) {d : ℕ} (h : ∃ b a, finrank ℝ ((G.contractAt hxy f).kerS b a) ≤ d) :
    ∃ b a, finrank ℝ (G.kerS b a) ≤ d := by
  obtain ⟨b, a, h⟩ := h
  obtain ⟨b, a, hb, ha, h⟩ := kerS_exists_pos _ h
  obtain ⟨b', a', h'⟩ := finrank_kerS_contract _ _ (pull_joins_at hxy hf) b a
  have h1 := G.pull_joins (Equiv.optionSubtypeNe y) (Equiv.optionSubtypeNe f) he₀
  rw [show (Equiv.optionSubtypeNe y).symm x = some ⟨x, hxy⟩ by simp [hxy]] at h1
  refine ⟨_, _, (G.finrank_kerS_pull _ _ b' a').trans (h'.trans ((finrank_ker_L0_le _ _ (pull_joins_at hxy hf) (.single h1) (fun e he => ?_) hb ha).trans h))⟩
  rw [mem_singleton.1 he]
  rcases h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2, h3] <;> simp

end step

/-- The number of edges that are not bridges. For a connected graph with as many edges as vertices this is the length of the cycle. -/
noncomputable def cycleLength {V E : Type*} (G : Multigraph V E) : ℕ := Nat.card {e // (G.delete e).Connected}

section count

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {G : Multigraph V E} {x y : V} (hxy : x ≠ y) {f : E} (hf : G.Joins f x y)

include hf

theorem delete_of_contract (hG : G.Connected) (e : {e // e ≠ f}) (h : ((G.contractAt hxy f).delete e).Connected) : (G.delete e.1).Connected := by
  rw [delete_connected (contractAt_connected hxy hf hG)] at h
  rw [delete_connected hG]
  rintro ⟨η, hη⟩
  refine h ⟨fun v => η v.1, funext fun e' => ?_⟩
  have h1 : η x = η y := by
    have h2 := congrFun hη f
    rw [Pi.single_eq_of_ne e.2.symm, cob_joins hf] at h2
    exact zmod_eq_of_add _ _ h2
  have h2 : ∀ p : V, η (cv ⟨x, hxy⟩ ((Equiv.optionSubtypeNe y).symm p) : {v // v ≠ y}).1 = η p := fun p => by
    by_cases hp : p = y
    · subst hp; simpa using h1
    · simp [hp]
  have h3 : (G.contractAt hxy f).cob (fun v => η v.1) e' = G.cob η e'.1 := by
    rw [cob_apply, cob_apply]
    exact congrArg₂ (· + ·) (h2 _) (h2 _)
  rw [h3, hη]
  by_cases h4 : e' = e
  · rw [h4, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h4, Pi.single_eq_of_ne fun h => h4 (Subtype.ext h)]

variable [Finite E]

theorem cycleLength_contract (hG : G.Connected) : (G.contractAt hxy f).cycleLength ≤ G.cycleLength :=
  Nat.card_le_card_of_injective (fun e => (⟨e.1.1, delete_of_contract hxy hf hG e.1 e.2⟩ : {e // (G.delete e).Connected}))
    fun e e' h => by
      have h1 : e.1.1 = e'.1.1 := congrArg (fun s : {e // (G.delete e).Connected} => s.1) h
      exact Subtype.ext (Subtype.ext h1)

theorem cycleLength_contract_succ (hG : G.Connected) (h : (G.delete f).Connected) : (G.contractAt hxy f).cycleLength + 1 ≤ G.cycleLength := by
  rw [cycleLength, ← Finite.card_option]
  refine Nat.card_le_card_of_injective (fun o => (o.elim ⟨f, h⟩ fun e => ⟨e.1.1, delete_of_contract hxy hf hG e.1 e.2⟩ : {e // (G.delete e).Connected})) ?_
  rintro (_ | e) (_ | e') h1
  · rfl
  · exact absurd (congrArg Subtype.val h1).symm e'.1.2
  · exact absurd (congrArg Subtype.val h1) e.1.2
  · have h2 : e.1.1 = e'.1.1 := congrArg (fun s : {e // (G.delete e).Connected} => s.1) h1
    exact congrArg some (Subtype.ext (Subtype.ext h2))

end count

theorem card_ne {T : Type*} [Fintype T] [DecidableEq T] (t : T) : Fintype.card {s // s ≠ t} + 1 = Fintype.card T := by
  rw [← Fintype.card_congr (Equiv.optionSubtypeNe t), Fintype.card_option]

theorem kerS_loops {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Multigraph V E) (h : ∀ u v : V, u = v) :
    finrank ℝ (G.kerS 0 1) = 0 := by
  have h1 : G.kerS 0 1 = ⊥ := (Submodule.eq_bot_iff _).2 fun u hu => Prod.ext (G.inj_loops h u.1 u.2 hu).1 (G.inj_loops h u.1 u.2 hu).2
  rw [h1, finrank_bot]

theorem finrank_tree_aux (n : ℕ) : ∀ (V : Type*) (E : Type*) [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Multigraph V E),
    Fintype.card V = n + 1 → G.Connected → Fintype.card V = Fintype.card E + 1 → ∃ b a, finrank ℝ (G.kerS b a) ≤ n := by
  induction n with
  | zero =>
    intro V E _ _ _ _ G hn hG hq
    obtain ⟨v, hv⟩ := Fintype.card_eq_one_iff.1 (hn.trans (zero_add 1))
    exact ⟨0, 1, (G.kerS_loops fun u w => (hv u).trans (hv w).symm).le⟩
  | succ n ih =>
    intro V E _ _ _ _ G hn hG hq
    obtain ⟨x, y, f, hxy, hf, -⟩ := exists_leaf hG (by omega) hq
    have h1 := card_ne y
    have h2 := card_ne f
    exact step_succ hxy hf (ih _ _ (G.contractAt hxy f) (by omega) (contractAt_connected hxy hf hG) (by omega))

theorem finrank_cycle_aux (n : ℕ) : ∀ (V : Type*) (E : Type*) [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Multigraph V E),
    Fintype.card V = n + 1 → G.Connected → Fintype.card E = Fintype.card V → ∃ b a, finrank ℝ (G.kerS b a) ≤ G.cycleLength - 1 := by
  induction n with
  | zero =>
    intro V E _ _ _ _ G hn hG hq
    obtain ⟨v, hv⟩ := Fintype.card_eq_one_iff.1 (hn.trans (zero_add 1))
    exact ⟨0, 1, (G.kerS_loops fun u w => (hv u).trans (hv w).symm).le.trans (Nat.zero_le _)⟩
  | succ n ih =>
    intro V E _ _ _ _ G hn hG hq
    obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨e₀, he₀⟩ := exists_delete_connected hG hq v₀
    by_cases hl : G.fst e₀ = G.snd e₀
    · obtain ⟨z, hz⟩ := Fintype.exists_ne_of_one_lt_card (by omega) (G.fst e₀)
      obtain ⟨f, x, y, hx, hy, hf⟩ := hG.exit (T := fun v => v = G.fst e₀) rfl hz
      have hxy : x ≠ y := fun h => hy (h ▸ hx)
      have h1 := card_ne y
      have h2 := card_ne f
      obtain ⟨b, a, h3⟩ := ih _ _ (G.contractAt hxy f) (by omega) (contractAt_connected hxy hf hG) (by omega)
      have h4 := cycleLength_contract hxy hf hG
      exact step_loop hxy hf (e₀ := e₀) (Or.inl ⟨hx.symm, by rw [← hl, hx]⟩) ⟨b, a, h3.trans (by omega)⟩
    · have hf : G.Joins e₀ (G.fst e₀) (G.snd e₀) := Or.inl ⟨rfl, rfl⟩
      have h1 := card_ne (G.snd e₀)
      have h2 := card_ne e₀
      have h5 := contractAt_connected hl hf hG
      obtain ⟨b, a, h3⟩ := ih _ _ (G.contractAt hl e₀) (by omega) h5 (by omega)
      have h4 := cycleLength_contract_succ hl hf hG he₀
      obtain ⟨e₁, he₁⟩ := exists_delete_connected h5 (by omega) ⟨G.fst e₀, hl⟩
      have h6 : 0 < (G.contractAt hl e₀).cycleLength := by
        have : Nonempty {e // ((G.contractAt hl e₀).delete e).Connected} := ⟨⟨e₁, he₁⟩⟩
        exact Nat.card_pos
      obtain ⟨b', a', h7⟩ := step_succ hl hf ⟨b, a, h3⟩
      exact ⟨b', a', h7.trans (by omega)⟩

end IsoDos.Multigraph
