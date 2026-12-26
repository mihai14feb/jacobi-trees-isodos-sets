import IsoDos.Generic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Contraction and the dimension of the kernel

The kernel consists of the directions that are orthogonal to all powers of all signed matrices. Its dimension does not increase when an edge with a
closed trail at one end is expanded.
-/

open Finset PowerSeries Module

namespace IsoDos

/-- The dimension of the kernel does not increase under small perturbations. -/
theorem exists_perturb_finrank {U W : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] [AddCommGroup W] [Module ℝ W]
    (F₀ F₁ : U →ₗ[ℝ] W) (c : ℝ) : ∃ B : ℝ, B ≠ 0 ∧ B ≠ c ∧ finrank ℝ (LinearMap.ker (F₀ + B⁻¹ • F₁)) ≤ finrank ℝ (LinearMap.ker F₀) := by
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.ker F₀)
  obtain ⟨B, h0, h1, h2⟩ := exists_perturb (F₀.domRestrict Q) (F₁.domRestrict Q)
    (fun u hu => Subtype.ext (Submodule.disjoint_def.1 hQ.disjoint u hu u.2)) c
  refine ⟨B, h0, h1, ?_⟩
  have h3 : Disjoint (LinearMap.ker (F₀ + B⁻¹ • F₁)) Q := Submodule.disjoint_def.2 fun u hu hq => congrArg Subtype.val (h2 ⟨u, hq⟩ hu)
  have h4 := Submodule.finrank_add_finrank_le_of_disjoint h3
  have h5 := Submodule.finrank_add_eq_of_isCompl hQ
  omega

namespace Multigraph

section kerS

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]

/-- The directions `(β, α)` in the parameter space that are orthogonal to all powers of all signed matrices. -/
def kerS (G : Multigraph V E) (b : V → ℝ) (a : E → ℝ) : Submodule ℝ ((V → ℝ) × (E → ℝ)) where
  carrier := {u | ∀ (s : E → Bool) (k : ℕ), Matrix.trace (G.ham b (tw s a) ^ k * G.ham u.1 (tw s u.2)) = 0}
  add_mem' {u u'} h h' s k := by
    rw [Prod.fst_add, Prod.snd_add, tw_add, ham_add, mul_add, Matrix.trace_add, h s k, h' s k, add_zero]
  zero_mem' s k := by
    have h1 : tw s (0 : E → ℝ) = 0 := by funext e; simp [tw]
    have h2 : G.ham (0 : V → ℝ) 0 = 0 := by ext i j; simp [ham_apply]
    rw [Prod.fst_zero, Prod.snd_zero, h1, h2, mul_zero, Matrix.trace_zero]
  smul_mem' r u h s k := by
    rw [Prod.smul_fst, Prod.smul_snd, tw_smul, ham_smul, Matrix.mul_smul, Matrix.trace_smul, h s k, smul_zero]

theorem mem_kerS {G : Multigraph V E} {b : V → ℝ} {a : E → ℝ} {u : (V → ℝ) × (E → ℝ)} :
    u ∈ G.kerS b a ↔ ∀ (s : E → Bool) (k : ℕ), Matrix.trace (G.ham b (tw s a) ^ k * G.ham u.1 (tw s u.2)) = 0 := Iff.rfl

end kerS

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G' : Multigraph (Option V) (Option E)) (x : V)

/-- The change of variables. -/
noncomputable def chv (b : V → ℝ) (a : E → ℝ) (B : ℝ) : ((Option V → ℝ) × (Option E → ℝ)) →ₗ[ℝ] ((V → ℝ) × (E → ℝ) × ℝ × ℝ) where
  toFun u := (B • bhat x u.1 (u.2 none), B • (G'.ahat x u.2 + ((12 / 25 * (u.1 none - u.1 (some x)) - 7 / 25 * u.2 none) / (b x - B)) • G'.atau x a),
    (12 / 25 * (u.1 none - u.1 (some x)) - 7 / 25 * u.2 none) / (b x - B), 16 / 25 * u.1 (some x) + 9 / 25 * u.1 none - 24 / 25 * u.2 none)
  map_add' u u' := by
    ext v
    · by_cases h : v = x <;> simp [bhat, h] <;> ring
    · simp [ahat]; ring
    · simp; ring
    · simp; ring
  map_smul' r u := by
    ext v
    · by_cases h : v = x <;> simp [bhat, h] <;> ring
    · simp [ahat]; ring
    · simp; ring
    · simp; ring

theorem mem_kerS_of_L0 {b : V → ℝ} {a : E → ℝ} {β : V → ℝ} {α : E → ℝ} {η : ℝ} (hu : G'.L0 x b a (β, α, 0, η) = 0) :
    η = 0 ∧ (β, α) ∈ (G'.contract x).kerS b a := by
  have h1 : ∀ s, C η + C 0 * G'.Wser x b (tw s a) - X * G'.Tr x b (tw s a) ((G'.contract x).ham β (tw s α)) = 0 := fun s => congrFun hu s
  have h1' : ∀ s, C η = X * G'.Tr x b (tw s a) ((G'.contract x).ham β (tw s α)) := fun s => by
    have := h1 s
    rw [map_zero, zero_mul, add_zero] at this
    exact sub_eq_zero.1 this
  have hη : η = 0 := by
    have := congrArg (coeff 0) (h1' fun _ => true)
    simpa using this
  subst hη
  refine ⟨rfl, fun s k => ?_⟩
  have := congrArg (coeff (k + 1)) (h1' s)
  rw [coeff_succ_X_mul, Tr, coeff_trace_res, map_zero, map_zero] at this
  exact this.symm

/-- The kernel of the leading term, without a condition on the graph. -/
theorem finrank_ker_L0_le_succ (b : V → ℝ) (a : E → ℝ) :
    finrank ℝ (LinearMap.ker (G'.L0 x b a)) ≤ finrank ℝ ((G'.contract x).kerS b a) + 1 := by
  let q : LinearMap.ker (G'.L0 x b a) →ₗ[ℝ] ℝ :=
    ((LinearMap.fst ℝ _ _).comp ((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ (V → ℝ) ((E → ℝ) × ℝ × ℝ)))).domRestrict _
  have h1 := q.finrank_range_add_finrank_ker
  have h2 : finrank ℝ (LinearMap.range q) ≤ 1 := (Submodule.finrank_le _).trans (finrank_self ℝ).le
  have h0 : ∀ u : LinearMap.ker q, u.1.1.2.2 = 0 ∧ (u.1.1.1, u.1.1.2.1) ∈ (G'.contract x).kerS b a := by
    rintro ⟨⟨⟨β, α, p, η⟩, hu⟩, hp⟩
    have hp' : p = 0 := hp
    subst hp'
    have h3 := G'.mem_kerS_of_L0 x hu
    exact ⟨Prod.ext rfl h3.1, h3.2⟩
  let pr : LinearMap.ker q →ₗ[ℝ] (G'.contract x).kerS b a :=
    { toFun := fun u => ⟨(u.1.1.1, u.1.1.2.1), (h0 u).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h4 : finrank ℝ (LinearMap.ker q) ≤ finrank ℝ ((G'.contract x).kerS b a) := by
    refine LinearMap.finrank_le_finrank_of_injective (f := pr) fun u u' huu => ?_
    have h5 : ((u.1.1.1, u.1.1.2.1) : (V → ℝ) × (E → ℝ)) = (u'.1.1.1, u'.1.1.2.1) := congrArg Subtype.val huu
    rw [Prod.mk.injEq] at h5
    exact Subtype.ext (Subtype.ext (Prod.ext h5.1 (Prod.ext h5.2 ((h0 u).1.trans (h0 u').1.symm))))
  omega

/-- The kernel of the leading term when there is a closed trail at `x`. -/
theorem finrank_ker_L0_le (hj : G'.Joins none (some x) none) {C₀ : Finset (Option E)} (ht : G'.Trail (some x) (some x) C₀)
    (hC : ∀ e ∈ C₀, G'.fst e ≠ none ∧ G'.snd e ≠ none) {b : V → ℝ} {a : E → ℝ} (hb : ∀ v, 0 ≤ b v) (ha : ∀ e, 0 < a e) :
    finrank ℝ (LinearMap.ker (G'.L0 x b a)) ≤ finrank ℝ ((G'.contract x).kerS b a) := by
  obtain ⟨D, j, hD, hW, hK⟩ := exists_hat G' x hj hb ha ht hC
  have h0 : ∀ u, G'.L0 x b a u = 0 → u.2.2 = 0 ∧ (u.1, u.2.1) ∈ (G'.contract x).kerS b a := by
    rintro ⟨β, α, p, η⟩ hu
    have h1 : ∀ s, C η + C p * G'.Wser x b (tw s a) - X * G'.Tr x b (tw s a) ((G'.contract x).ham β (tw s α)) = 0 := fun s => congrFun hu s
    have hp : p = 0 := by
      have h2 : hat D (fun s => coeff j (C η) + p * coeff j (G'.Wser x b (tw s a)) +
          (-1) * coeff j (X * G'.Tr x b (tw s a) ((G'.contract x).ham β (tw s α)))) = 0 := by
        rw [← hat_zero D]
        congr 1; funext s
        have h3 := congrArg (coeff j) (h1 s)
        rw [map_sub, map_add, coeff_C_mul, map_zero] at h3
        linarith
      rw [hat_add, hat_add, hat_mul, hat_mul, hK, hat_const hD, mul_zero, add_zero, zero_add] at h2
      exact (mul_eq_zero.1 h2).resolve_right hW
    subst hp
    have h3 := G'.mem_kerS_of_L0 x hu
    exact ⟨Prod.ext rfl h3.1, h3.2⟩
  let pr : ((V → ℝ) × (E → ℝ) × ℝ × ℝ) →ₗ[ℝ] ((V → ℝ) × (E → ℝ)) :=
    (LinearMap.fst ℝ _ _).prod ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _))
  refine LinearMap.finrank_le_finrank_of_injective (f := pr.restrict (p := LinearMap.ker (G'.L0 x b a)) (q := (G'.contract x).kerS b a)
    fun u hu => (h0 u hu).2) (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun u hu => ?_))
  have h1 : ((u.1.1, u.1.2.1) : (V → ℝ) × (E → ℝ)) = 0 := congrArg Subtype.val hu
  have h2 := (h0 u.1 u.2).1
  rw [Prod.mk_eq_zero] at h1
  exact Subtype.ext (Prod.ext h1.1 (Prod.ext h1.2 h2))

omit [DecidableEq E] in
/-- **Contraction.** The kernel at some point of the expanded graph is not larger than the kernel of the leading term. -/
theorem finrank_kerS_contract (hj : G'.Joins none (some x) none) (b : V → ℝ) (a : E → ℝ) :
    ∃ b' a', finrank ℝ (G'.kerS b' a') ≤ finrank ℝ (LinearMap.ker (G'.L0 x b a)) := by
  obtain ⟨B, hB0, hBb, hB⟩ := exists_perturb_finrank (G'.L0 x b a) (G'.L1 x b a) (b x)
  let b' : Option V → ℝ := fun v => match v with
    | none => 16 / 25 * b x + 9 / 25 * B
    | some v => if v = x then 9 / 25 * b x + 16 / 25 * B else b v
  let a' : Option E → ℝ := fun e => match e with
    | none => 12 / 25 * (b x - B)
    | some e => (kk x (G'.fst (some e)) * kk x (G'.snd (some e)))⁻¹ * a e
  have hkk : ∀ e, kk x (G'.fst (some e)) * kk x (G'.snd (some e)) ≠ 0 := fun e => mul_ne_zero (kk_ne_zero _ _) (kk_ne_zero _ _)
  have hbB : b x - B ≠ 0 := sub_ne_zero.2 hBb.symm
  have hker : ∀ u ∈ G'.kerS b' a', G'.chv x b a B u ∈ LinearMap.ker (G'.L0 x b a + B⁻¹ • G'.L1 x b a) := by
    rintro ⟨β', α'⟩ h
    let s' : (E → Bool) → Option E → Bool := fun s e => match e with
      | none => true
      | some e => s e
    have hah : ∀ s α', G'.ahat x (tw (s' s) α') = tw s (G'.ahat x α') := fun s α' => by
      funext e; simp only [ahat, tw, s']; ring
    have haa : G'.ahat x a' = a := by
      funext e; simp only [ahat, a']; rw [← mul_assoc, mul_inv_cancel₀ (hkk e), one_mul]
    have hbb : bhat x b' (a' none) = b := by
      funext v
      by_cases hv : v = x
      · subst hv; simp only [bhat, b', a', ite_true]; ring
      · simp [bhat, b', hv]
    change G'.L0 x b a (G'.chv x b a B (β', α')) + B⁻¹ • G'.L1 x b a (G'.chv x b a B (β', α')) = 0
    simp only [chv, LinearMap.coe_mk, AddHom.coe_mk]
    set β := bhat x β' (α' none) with hβ
    set η := 16 / 25 * β' (some x) + 9 / 25 * β' none - 24 / 25 * α' none with hη
    set σ := 12 / 25 * (β' none - β' (some x)) - 7 / 25 * α' none with hσ
    set p := σ / (b x - B) with hp
    have hpσ : σ = (b x - B) * p := by rw [hp, mul_div_cancel₀ _ hbB]
    set α := G'.ahat x α' + p • G'.atau x a with hα
    have hat' : ∀ s, G'.atau x (tw s a) = tw s (G'.atau x a) := fun s => by funext e; simp only [atau, tw]; ring
    have hαs : ∀ s, tw s (G'.ahat x α') = tw s α + (-p) • G'.atau x (tw s a) := fun s => by
      rw [hat', hα, tw_add, tw_smul]; simp
    funext s
    have h1 := blk_trace (n := B + G'.nu x (tw s a)) (h := G'.hv x (tw s a)) (H := (G'.contract x).ham b (tw s a)) (ham_transpose _ _ _)
      (n' := η + G'.nu x (tw s α + (-p) • G'.atau x (tw s a)))
      (k := fun v => (if v = x then (b x - B) * p else 0) + G'.hv x (tw s α + (-p) • G'.atau x (tw s a)) v)
      (K := (G'.contract x).ham β (tw s α + (-p) • G'.atau x (tw s a))) fun k => by
        have h2 := h (s' s) k
        rw [← trace_conj x, rot_ham G' x hj, rot_ham G' x hj, hah, hah, haa] at h2
        simp only [show tw (s' s) a' none = a' none by simp [tw, s'], show tw (s' s) α' none = α' none by simp [tw, s'], hbb, ← hβ, ← hη, ← hσ] at h2
        rw [hαs, hpσ] at h2
        have e1 : 16 / 25 * b' (some x) + 9 / 25 * b' none - 24 / 25 * a' none = B := by
          simp only [b', a', ite_true]; ring
        have e2 : (fun v => (if v = x then 12 / 25 * (b' none - b' (some x)) - 7 / 25 * a' none else 0) + G'.hv x (tw s a) v) = G'.hv x (tw s a) := by
          funext v
          have : 12 / 25 * (b' none - b' (some x)) - 7 / 25 * a' none = 0 := by simp only [b', a', ite_true]; ring
          rw [this, ite_self, zero_add]
        rw [e1, e2] at h2
        exact h2
    have h3 := (G'.key_identity x b (tw s a) β (tw s α) p η B)
    rw [show ∀ K, Matrix.trace (res ((G'.contract x).ham b (tw s a)) * K.map C) = G'.Tr x b (tw s a) K from fun _ => rfl] at h1
    have h4 : G'.L0 x b a (B • β, B • α, p, η) s = C η + C p * G'.Wser x b (tw s a) - X * (C B * G'.Tr x b (tw s a) ((G'.contract x).ham β (tw s α))) := by
      change C η + C p * G'.Wser x b (tw s a) - X * G'.Tr x b (tw s a) ((G'.contract x).ham (B • β) (tw s (B • α))) = _
      rw [tw_smul, ham_smul, Tr_smul]
    have h5 : (B⁻¹ • G'.L1 x b a (B • β, B • α, p, η)) s = G'.F1 x b (tw s a) (tw s α) ((G'.contract x).ham β (tw s α)) := by
      have h6 : (B • β, B • α, p, η) = B • (β, α, B⁻¹ * p, B⁻¹ * η) := by
        ext <;> simp [mul_inv_cancel_left₀ hB0]
      rw [h6, map_smul, smul_smul, inv_mul_cancel₀ hB0, one_smul]; rfl
    rw [Pi.add_apply, h4, h5, Pi.zero_apply]
    refine Eq.trans ?_ (h3.symm.trans h1)
    ring
  refine ⟨b', a', le_trans (LinearMap.finrank_le_finrank_of_injective (f := (G'.chv x b a B).restrict hker)
    (LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 ?_))) hB⟩
  rintro ⟨⟨β', α'⟩, hmem⟩ hu
  have hu' : G'.chv x b a B (β', α') = 0 := congrArg Subtype.val hu
  simp only [chv, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero] at hu'
  obtain ⟨h1, h2, h3, h4⟩ := hu'
  have h1' := (smul_eq_zero.1 h1).resolve_left hB0
  have h2' := (smul_eq_zero.1 h2).resolve_left hB0
  have h5 := (div_eq_zero_iff.1 h3).resolve_right hbB
  rw [h3, zero_smul, add_zero] at h2'
  have h7 : 9 / 25 * β' (some x) + 16 / 25 * β' none + 24 / 25 * α' none = 0 := by
    have := congrFun h1' x
    simpa [bhat] using this
  refine Subtype.ext (Prod.ext (funext fun v => ?_) (funext fun e => ?_))
  · change β' v = 0
    cases v with
    | none => linarith
    | some v =>
      by_cases hv : v = x
      · subst hv; linarith
      · have := congrFun h1' v
        simpa [bhat, hv] using this
  · change α' e = 0
    cases e with
    | none => linarith
    | some e => exact (mul_eq_zero.1 (congrFun h2' e)).resolve_left (hkk e)

end Multigraph

end IsoDos
