import IsoDos.Rotate
import IsoDos.TrailCoeff
import IsoDos.Perturb

/-!
# Contraction and injectivity
-/

open Finset PowerSeries

namespace IsoDos.Multigraph

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]

/-- A direction `(β, α)` in the parameter space that is orthogonal to all powers of all signed matrices is zero. -/
def Inj (G : Multigraph V E) (b : V → ℝ) (a : E → ℝ) : Prop := ∀ (β : V → ℝ) (α : E → ℝ),
  (∀ (s : E → Bool) (k : ℕ), Matrix.trace (G.ham b (tw s a) ^ k * G.ham β (tw s α)) = 0) → β = 0 ∧ α = 0

omit [Fintype E] in
theorem tw_add (s : E → Bool) (a a' : E → ℝ) : tw s (a + a') = tw s a + tw s a' := by funext e; simp [tw, mul_add]
omit [Fintype E] in
theorem tw_smul (s : E → Bool) (r : ℝ) (a : E → ℝ) : tw s (r • a) = r • tw s a := by funext e; simp [tw]; ring

variable (G' : Multigraph (Option V) (Option E)) (x : V)

/-- The leading part of the linear system. -/
noncomputable def L0 (b : V → ℝ) (a : E → ℝ) : ((V → ℝ) × (E → ℝ) × ℝ × ℝ) →ₗ[ℝ] ((E → Bool) → ℝ⟦X⟧) where
  toFun u s := C u.2.2.2 + C u.2.2.1 * G'.Wser x b (tw s a) - X * G'.Tr x b (tw s a) ((G'.contract x).ham u.1 (tw s u.2.1))
  map_add' u u' := by
    funext s
    simp only [Prod.fst_add, Prod.snd_add, map_add, tw_add, ham_add, Tr_add, Pi.add_apply]; ring
  map_smul' r u := by
    funext s
    simp only [Prod.smul_fst, Prod.smul_snd, tw_smul, ham_smul, Tr_smul, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, smul_eq_C_mul]; ring

/-- The part of lower order. -/
noncomputable def L1 (b : V → ℝ) (a : E → ℝ) : ((V → ℝ) × (E → ℝ) × ℝ × ℝ) →ₗ[ℝ] ((E → Bool) → ℝ⟦X⟧) where
  toFun u s := G'.F1 x b (tw s a) (tw s u.2.1) ((G'.contract x).ham u.1 (tw s u.2.1))
  map_add' u u' := by
    funext s
    simp only [F1, Prod.fst_add, Prod.snd_add, map_add, tw_add, ham_add, Tr_add, Qd_add, nu_add, hv_add, Pi.add_apply, add_mul, sum_add_distrib]; ring
  map_smul' r u := by
    funext s
    simp only [F1, Prod.smul_fst, Prod.smul_snd, tw_smul, ham_smul, Tr_smul, Qd_smul, nu_smul, hv_smul, Pi.smul_apply, map_mul, RingHom.id_apply,
      smul_eq_C_mul, mul_assoc, ← mul_sum]; ring

variable [DecidableEq E]

/-- **Contraction.** If the contracted graph is injective at a point with positive parameters and there is a closed trail at `x` that avoids the
other end of the contracted edge, then the graph is injective at some point. -/
theorem inj_of_contract (hj : G'.Joins none (some x) none) {C₀ : Finset (Option E)} (ht : G'.Trail (some x) (some x) C₀)
    (hC : ∀ e ∈ C₀, G'.fst e ≠ none ∧ G'.snd e ≠ none) {b : V → ℝ} {a : E → ℝ} (hb : ∀ v, 0 ≤ b v) (ha : ∀ e, 0 < a e)
    (hinj : (G'.contract x).Inj b a) : ∃ b' a', G'.Inj b' a' := by
  obtain ⟨D, j, hD, hW, hK⟩ := exists_hat G' x hj hb ha ht hC
  have h0 : ∀ u, G'.L0 x b a u = 0 → u = 0 := by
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
    have h1' : ∀ s, C η = X * G'.Tr x b (tw s a) ((G'.contract x).ham β (tw s α)) := fun s => by
      have := h1 s
      rw [map_zero, zero_mul, add_zero] at this
      exact sub_eq_zero.1 this
    have hη : η = 0 := by
      have := congrArg (coeff 0) (h1' fun _ => true)
      simpa using this
    subst hη
    obtain ⟨rfl, rfl⟩ := hinj β α fun s k => by
      have := congrArg (coeff (k + 1)) (h1' s)
      rw [coeff_succ_X_mul, Tr, coeff_trace_res, map_zero, map_zero] at this
      exact this.symm
    rfl
  obtain ⟨B, hB0, hBb, hB⟩ := exists_perturb (G'.L0 x b a) (G'.L1 x b a) h0 (b x)
  let b' : Option V → ℝ := fun v => match v with
    | none => 16 / 25 * b x + 9 / 25 * B
    | some v => if v = x then 9 / 25 * b x + 16 / 25 * B else b v
  let a' : Option E → ℝ := fun e => match e with
    | none => 12 / 25 * (b x - B)
    | some e => (kk x (G'.fst (some e)) * kk x (G'.snd (some e)))⁻¹ * a e
  refine ⟨b', a', fun β' α' h => ?_⟩
  have hkk : ∀ e, kk x (G'.fst (some e)) * kk x (G'.snd (some e)) ≠ 0 := fun e => mul_ne_zero (kk_ne_zero _ _) (kk_ne_zero _ _)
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
  set β := bhat x β' (α' none) with hβ
  set η := 16 / 25 * β' (some x) + 9 / 25 * β' none - 24 / 25 * α' none with hη
  set σ := 12 / 25 * (β' none - β' (some x)) - 7 / 25 * α' none with hσ
  set p := σ / (b x - B) with hp
  have hpσ : σ = (b x - B) * p := by rw [hp, mul_div_cancel₀ _ (sub_ne_zero.2 hBb.symm)]
  set α := G'.ahat x α' + p • G'.atau x a with hα
  have hat' : ∀ s, G'.atau x (tw s a) = tw s (G'.atau x a) := fun s => by funext e; simp only [atau, tw]; ring
  have hαs : ∀ s, tw s (G'.ahat x α') = tw s α + (-p) • G'.atau x (tw s a) := fun s => by
    rw [hat', hα, tw_add, tw_smul]; simp
  have hkey : G'.L0 x b a (B • β, B • α, p, η) + B⁻¹ • G'.L1 x b a (B • β, B • α, p, η) = 0 := by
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
  have hu := hB _ hkey
  simp only [Prod.mk_eq_zero] at hu
  obtain ⟨h1, h2, h3, h4⟩ := hu
  have h1' : β = 0 := (smul_eq_zero.1 h1).resolve_left hB0
  have h2' : α = 0 := (smul_eq_zero.1 h2).resolve_left hB0
  have h5 : σ = 0 := by rw [hpσ, h3, mul_zero]
  have h6 : G'.ahat x α' = 0 := by rw [hα, h3, zero_smul, add_zero] at h2'; exact h2'
  have h7 : 9 / 25 * β' (some x) + 16 / 25 * β' none + 24 / 25 * α' none = 0 := by
    have := congrFun h1' x
    simpa [hβ, bhat] using this
  refine ⟨?_, ?_⟩
  · funext v
    cases v with
    | none => simp only [Pi.zero_apply]; linarith
    | some v =>
      by_cases hv : v = x
      · subst hv; simp only [Pi.zero_apply]; linarith
      · have := congrFun h1' v
        simpa [hβ, bhat, hv] using this
  · funext e
    cases e with
    | none => simp only [Pi.zero_apply]; linarith
    | some e => exact (mul_eq_zero.1 (congrFun h6 e)).resolve_left (hkk e)

end IsoDos.Multigraph
