import IsoDos.Contract
import IsoDos.GraphLemma

/-!
# The coefficient of a closed trail
-/

open Finset PowerSeries

namespace IsoDos

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem hat_lin (e₀ : E) (c : E → ℝ) : hat {e₀} (fun s => ∑ e, sg (s e) * c e) = Fintype.card (E → Bool) * c e₀ := by
  rw [hat_sum, Finset.sum_eq_single e₀ (fun e _ he => ?_) (fun h => absurd (mem_univ _) h)]
  · rw [hat_sg, symmDiff_self]; exact hat_empty_const _
  · rw [hat_sg]
    exact hat_const ⟨e, mem_symmDiff.2 (Or.inr ⟨mem_singleton_self _, by simpa using he⟩)⟩ _

namespace Multigraph

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem deg_pow (G : Multigraph V E) {n : ℕ} (b : V → ℝ) (a : E → ℝ) {u : (E → Bool) → V → ℝ} (hu : ∀ i, Deg n fun s => u s i) (m : ℕ) :
    ∀ i, Deg (n + m) fun s => (G.ham b (tw s a) ^ m).mulVec (u s) i := by
  induction m with
  | zero => simpa using hu
  | succ m ih =>
    intro i
    have : Deg (n + m + 1) _ := deg_mulVec G b a ih i
    simp only [Matrix.mulVec_mulVec, ← pow_succ'] at this
    exact this

theorem pos_pow (G : Multigraph V E) {b : V → ℝ} {a : E → ℝ} (hb : ∀ v, 0 ≤ b v) (ha : ∀ e, 0 ≤ a e) {u : (E → Bool) → V → ℝ}
    (hu : ∀ i, Pos fun s => u s i) (m : ℕ) : ∀ i, Pos fun s => (G.ham b (tw s a) ^ m).mulVec (u s) i := by
  induction m with
  | zero => simpa using hu
  | succ m ih =>
    intro i
    have := pos_mulVec G hb ha ih i
    simpa only [Matrix.mulVec_mulVec, ← pow_succ'] using this

theorem deg_trace (G : Multigraph V E) (b : V → ℝ) (a : E → ℝ) (β : V → ℝ) (α : E → ℝ) (m : ℕ) :
    Deg (m + 1) fun s => Matrix.trace (G.ham b (tw s a) ^ m * G.ham β (tw s α)) := by
  have h1 : ∀ s, Matrix.trace (G.ham b (tw s a) ^ m * G.ham β (tw s α)) =
      ∑ i, (G.ham β (tw s α)).mulVec (fun l => (G.ham b (tw s a) ^ m).mulVec (Pi.single i 1) l) i := fun s => by
    rw [Matrix.trace_mul_comm]
    refine sum_congr rfl fun i _ => ?_
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  simp only [h1]
  refine Deg.sum _ fun i _ => ?_
  refine deg_mulVec G β α (u := fun s l => (G.ham b (tw s a) ^ m).mulVec (Pi.single i 1) l) (fun l => ?_) i
  have := deg_pow G (n := 0) b a (u := fun _ => Pi.single i 1) (fun j => deg_const 0 _) m l
  simpa using this

variable (G' : Multigraph (Option V) (Option E)) (x : V)

/-- The border made of the darts that start at `p`. -/
noncomputable def Xv (p : Option V) (a : E → ℝ) (v : V) : ℝ := ∑ e, a e * ((if G'.fst (some e) = p then 1 else 0) * (if cv x (G'.snd (some e)) = v then 1 else 0) +
  (if G'.snd (some e) = p then 1 else 0) * if cv x (G'.fst (some e)) = v then 1 else 0)

omit [Fintype V] [DecidableEq E] in
theorem hv_eq (a : E → ℝ) (v : V) : G'.hv x a v = -4 / 3 * G'.Xv x (some x) a v + 3 / 4 * G'.Xv x none a v := by
  have h1 : ∀ p : Option V, tt x p = -4 / 3 * (if p = some x then 1 else 0) + 3 / 4 * if p = none then 1 else 0 := fun p => by
    cases p with
    | none => simp [tt]
    | some u => by_cases h : u = x <;> simp [tt, h]
  simp only [hv, Xv, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [h1 (G'.fst (some e)), h1 (G'.snd (some e))]; ring

omit [Fintype V] [DecidableEq E] in
theorem ham_h2_eq (a : E → ℝ) (v : V) : (G'.contract x).ham 0 a x v + G'.h2 x a v =
    25 / 9 * G'.Xv x (some x) a v + 25 / 16 * G'.Xv x none a v := by
  have h1 : ∀ p : Option V, tt x p ^ 2 = 16 / 9 * (if p = some x then 1 else 0) + 9 / 16 * if p = none then 1 else 0 := fun p => by
    cases p with
    | none => simp [tt]; norm_num
    | some u => by_cases h : u = x <;> simp [tt, h]; norm_num
  have h2 : ∀ p : Option V, (if cv x p = x then (1 : ℝ) else 0) = (if p = some x then 1 else 0) + if p = none then 1 else 0 := fun p => by
    cases p with
    | none => simp
    | some u => by_cases h : u = x <;> simp [h]
  simp only [contract_ham, h2, Pi.zero_apply, ite_self, zero_add, Multigraph.h2, Xv, mul_sum, ← sum_add_distrib, ite_and_mul]
  refine sum_congr rfl fun e _ => ?_
  rw [h1 (G'.fst (some e)), h1 (G'.snd (some e))]; ring

omit [Fintype V] [DecidableEq E] in
theorem Xv_tw (p : Option V) (a : E → ℝ) (s : E → Bool) (v : V) : G'.Xv x p (tw s a) v =
    ∑ e, sg (s e) * (a e * ((if G'.fst (some e) = p then 1 else 0) * (if cv x (G'.snd (some e)) = v then 1 else 0) +
      (if G'.snd (some e) = p then 1 else 0) * if cv x (G'.fst (some e)) = v then 1 else 0)) :=
  sum_congr rfl fun e _ => by rw [tw]; ring

omit [Fintype V] in
theorem deg_Xv (p : Option V) (a : E → ℝ) (v : V) : Deg 1 fun s => G'.Xv x p (tw s a) v := by
  simp only [Xv_tw]
  exact Deg.sum _ fun e _ => (deg_const 0 _).sg e

theorem ite_nonneg' (p : Prop) [Decidable p] : (0 : ℝ) ≤ if p then 1 else 0 := by split_ifs <;> norm_num

omit [Fintype V] in
theorem pos_Xv (p : Option V) {a : E → ℝ} (ha : ∀ e, 0 ≤ a e) (v : V) : Pos fun s => G'.Xv x p (tw s a) v := by
  simp only [Xv_tw]
  exact Pos.sum _ fun e _ => (pos_const (mul_nonneg (ha e) (add_nonneg (mul_nonneg (ite_nonneg' _) (ite_nonneg' _))
    (mul_nonneg (ite_nonneg' _) (ite_nonneg' _))))).sg e

omit [DecidableEq E] in
theorem Xv_dot (p : Option V) (a : E → ℝ) (s : E → Bool) (u : V → ℝ) : ∑ v, G'.Xv x p (tw s a) v * u v =
    ∑ e, sg (s e) * (a e * ((if G'.fst (some e) = p then 1 else 0) * u (cv x (G'.snd (some e))) +
      (if G'.snd (some e) = p then 1 else 0) * u (cv x (G'.fst (some e))))) := by
  simp only [Xv_tw, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  have h1 : ∀ w : V, ∑ v, (if w = v then (1 : ℝ) else 0) * u v = u w := fun w => by simp
  rw [← h1 (cv x (G'.snd (some e))), ← h1 (cv x (G'.fst (some e)))]
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => by ring

/-- Darts that start at `none` do not contribute to a trail that avoids `none`. -/
theorem hat_none {D : Finset E} (hD : ∀ e ∈ D, G'.fst (some e) ≠ none ∧ G'.snd (some e) ≠ none) (a : E → ℝ) {u : (E → Bool) → V → ℝ}
    (hu : ∀ i, Deg D.card fun s => u s i) : hat D (fun s => ∑ v, G'.Xv x none (tw s a) v * u s v) = 0 := by
  simp only [Xv_dot]
  rw [hat_sum]
  refine sum_eq_zero fun e _ => ?_
  by_cases he : e ∈ D
  · simp [(hD e he).1, (hD e he).2, hat_zero]
  · have h1 : D.card < (symmDiff D {e}).card := by
      have : insert e D ⊆ symmDiff D {e} := fun y hy => by
        rcases mem_insert.1 hy with rfl | hy
        · exact mem_symmDiff.2 (Or.inr ⟨mem_singleton_self _, he⟩)
        · exact mem_symmDiff.2 (Or.inl ⟨hy, fun h => he (mem_singleton.1 h ▸ hy)⟩)
      have := card_le_card this
      rw [card_insert_of_notMem he] at this; omega
    rw [hat_sg]
    have h2 : Deg D.card fun s => a e * ((if G'.fst (some e) = none then 1 else 0) * u s (cv x (G'.snd (some e))) +
        (if G'.snd (some e) = none then 1 else 0) * u s (cv x (G'.fst (some e)))) := (((hu _).mul _).add ((hu _).mul _)).mul _
    exact h2 _ h1

/-- One more step along a trail. -/
theorem hat_dot_pos {a : E → ℝ} (ha : ∀ e, 0 < a e) {u : (E → Bool) → V → ℝ} (hu : ∀ i, Pos fun s => u s i) {e : E} {j : V}
    (he : G'.Joins (some e) (some x) (some j)) {D : Finset E} (heD : e ∉ D) (hD : 0 < hat D fun s => u s j) :
    0 < hat (insert e D) fun s => ∑ v, G'.Xv x (some x) (tw s a) v * u s v := by
  simp only [Xv_dot]
  have hP : ∀ e', Pos fun s => a e' * ((if G'.fst (some e') = some x then 1 else 0) * u s (cv x (G'.snd (some e'))) +
      (if G'.snd (some e') = some x then 1 else 0) * u s (cv x (G'.fst (some e')))) := fun e' =>
    (((hu _).mul (ite_nonneg' _)).add ((hu _).mul (ite_nonneg' _))).mul (ha e').le
  rw [hat_sum]
  refine sum_pos' (fun e' _ => (hP e').sg e' _) ⟨e, mem_univ _, ?_⟩
  rw [hat_sg, symmDiff_insert_self heD, hat_mul, hat_add, hat_mul, hat_mul]
  refine mul_pos (ha e) ?_
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine add_pos_of_pos_of_nonneg ?_ (mul_nonneg (ite_nonneg' _) (hu _ _))
    simpa [h1, h2] using hD
  · refine add_pos_of_nonneg_of_pos (mul_nonneg (ite_nonneg' _) (hu _ _)) ?_
    simpa [h1, h2] using hD

theorem trail_pos (hj : G'.Joins none (some x) none) {b : V → ℝ} {a : E → ℝ} (hb : ∀ v, 0 ≤ b v) (ha : ∀ e, 0 < a e) {u w : Option V}
    {C : Finset (Option E)} (ht : G'.Trail u w C) (hC : ∀ e ∈ C, G'.fst e ≠ none ∧ G'.snd e ≠ none) (hw : w = some x) :
    ∃ (u₀ : V) (n : ℕ) (D : Finset E), u = some u₀ ∧ C = D.map Function.Embedding.some ∧ D.card = n + 1 ∧
      0 < hat D fun s => ((G'.contract x).ham b (tw s a) ^ n).mulVec (G'.Xv x (some x) (tw s a)) u₀ := by
  have he0 : ∀ e, (G'.fst e ≠ none ∧ G'.snd e ≠ none) → ∃ e₀, e = some e₀ := fun e he => by
    cases e with
    | none =>
      rcases hj with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd h he.2
      · exact absurd h he.1
    | some e => exact ⟨e, rfl⟩
  have hu0 : ∀ e u v, G'.Joins e u v → (G'.fst e ≠ none ∧ G'.snd e ≠ none) → ∃ u₀, u = some u₀ := fun e u v h he => by
    cases u with
    | none =>
      rcases h with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h he.1
      · exact absurd h he.2
    | some u => exact ⟨u, rfl⟩
  induction ht with
  | @single e u v he =>
    have h1 := hC e (mem_singleton_self _)
    obtain ⟨e₀, rfl⟩ := he0 e h1
    obtain ⟨u₀, rfl⟩ := hu0 _ _ _ he h1
    subst hw
    refine ⟨u₀, 0, {e₀}, rfl, by simp, by simp, ?_⟩
    simp only [pow_zero, Matrix.one_mulVec, Xv_tw]
    rw [hat_lin]
    refine mul_pos (by exact_mod_cast Fintype.card_pos) (mul_pos (ha _) ?_)
    rcases he with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · refine add_pos_of_nonneg_of_pos (mul_nonneg (ite_nonneg' _) (ite_nonneg' _)) ?_
      simp [h2, h3]
    · refine add_pos_of_pos_of_nonneg ?_ (mul_nonneg (ite_nonneg' _) (ite_nonneg' _))
      simp [h2, h3]
  | @cons e u v w C he heC _ ih =>
    have h1 := hC e (mem_insert_self _ _)
    obtain ⟨e₀, rfl⟩ := he0 e h1
    obtain ⟨u₀, rfl⟩ := hu0 _ _ _ he h1
    obtain ⟨v₀, n, D, rfl, rfl, h2, h3⟩ := ih (fun e' h => hC e' (mem_insert_of_mem h)) hw
    have heD : e₀ ∉ D := fun h => heC (by simpa using h)
    refine ⟨u₀, n + 1, insert e₀ D, rfl, by rw [map_insert]; rfl, by rw [card_insert_of_notMem heD, h2], ?_⟩
    have h4 := hat_mulVec_pos (G'.contract x) hb ha (pos_pow _ hb (fun e => (ha e).le) (pos_Xv G' x (some x) fun e => (ha e).le) n)
      (e := e₀) (i := u₀) (j := v₀) (by
        rcases he with ⟨h5, h6⟩ | ⟨h5, h6⟩
        · exact Or.inl ⟨by simp [h5], by simp [h6]⟩
        · exact Or.inr ⟨by simp [h5], by simp [h6]⟩) heD h3
    simpa only [Matrix.mulVec_mulVec, ← pow_succ'] using h4

omit [DecidableEq E] in
theorem coeff_rv (b : V → ℝ) (a : E → ℝ) (n : ℕ) (v : V) :
    coeff n (G'.rv x b a v) = ((G'.contract x).ham b a ^ n).mulVec (G'.hv x a) v := by
  simp only [rv, rvec, map_sum, coeff_mul_C, coeff_res, Matrix.mulVec, dotProduct]

omit [DecidableEq E] in
theorem coeff_zero_Wser (b : V → ℝ) (a : E → ℝ) : coeff 0 (G'.Wser x b a) = -G'.nu x (G'.atau x a) - 2 * G'.hv x a x := by
  have h1 : (2 : ℝ⟦X⟧) = C 2 := (map_ofNat C 2).symm
  rw [Wser, h1, mul_comm (C (2 : ℝ)) X, mul_assoc X]
  simp

omit [DecidableEq E] in
theorem coeff_succ_Wser (b : V → ℝ) (a : E → ℝ) (n : ℕ) : coeff (n + 1) (G'.Wser x b a) =
    -2 * ∑ v, ((G'.contract x).ham 0 a x v + G'.h2 x a v) * ((G'.contract x).ham b a ^ n).mulVec (G'.hv x a) v := by
  have h1 : (2 : ℝ⟦X⟧) = C 2 := (map_ofNat C 2).symm
  rw [Wser, h1, mul_comm (C (2 : ℝ)) X, mul_assoc X, ← map_mul, ← map_neg, map_sub, map_sub, coeff_succ_X_mul, coeff_C, coeff_C,
    ite_eq_right (by omega), ite_eq_right (by omega), coeff_C_mul, map_sum]
  simp only [coeff_C_mul, coeff_rv]
  ring

/-- **The coefficient of a closed trail that avoids `none`** is different from zero in the rotation term, and zero in the other terms. -/
theorem exists_hat (hj : G'.Joins none (some x) none) {b : V → ℝ} {a : E → ℝ} (hb : ∀ v, 0 ≤ b v) (ha : ∀ e, 0 < a e)
    {C : Finset (Option E)} (ht : G'.Trail (some x) (some x) C) (hC : ∀ e ∈ C, G'.fst e ≠ none ∧ G'.snd e ≠ none) :
    ∃ (D : Finset E) (j : ℕ), D.Nonempty ∧ hat D (fun s => coeff j (G'.Wser x b (tw s a))) ≠ 0 ∧
      ∀ β α, hat D (fun s => coeff j (X * G'.Tr x b (tw s a) ((G'.contract x).ham β (tw s α)))) = 0 := by
  have hcard : (0 : ℝ) < Fintype.card (E → Bool) := by exact_mod_cast Fintype.card_pos
  have he0 : ∀ e, (G'.fst e ≠ none ∧ G'.snd e ≠ none) → ∃ e₀, e = some e₀ := fun e he => by
    cases e with
    | none =>
      rcases hj with ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd h he.2
      · exact absurd h he.1
    | some e => exact ⟨e, rfl⟩
  cases ht with
  | @single e _ _ he =>
    obtain ⟨e₀, rfl⟩ := he0 e (hC e (mem_singleton_self _))
    have hf : G'.fst (some e₀) = some x ∧ G'.snd (some e₀) = some x := he.elim id id
    refine ⟨{e₀}, 0, singleton_nonempty _, ?_, fun β α => by simp [hat_zero]⟩
    have h1 : ∀ s, coeff 0 (G'.Wser x b (tw s a)) = ∑ e, sg (s e) * (a e * (-((tt x (G'.fst (some e)) + tt x (G'.snd (some e))) *
        (2 * (tt x (G'.fst (some e)) * tt x (G'.snd (some e))))) - 2 * (tt x (G'.snd (some e)) * (if cv x (G'.fst (some e)) = x then 1 else 0) +
          tt x (G'.fst (some e)) * if cv x (G'.snd (some e)) = x then 1 else 0))) := fun s => by
      rw [coeff_zero_Wser, nu, hv, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun e _ => ?_
      rw [atau, tw]; ring
    simp only [h1]
    rw [hat_lin]
    refine mul_ne_zero hcard.ne' (mul_ne_zero (ha _).ne' ?_)
    rw [hf.1, hf.2]
    norm_num [tt]
  | @cons e _ v _ C he heC ht =>
    obtain ⟨e₀, rfl⟩ := he0 e (hC e (mem_insert_self _ _))
    obtain ⟨v₀, n, D, rfl, rfl, h2, h3⟩ := trail_pos G' x hj hb ha ht (fun e' h => hC e' (mem_insert_of_mem h)) rfl
    have heD : e₀ ∉ D := fun h => heC (by simpa using h)
    have hc : (insert e₀ D).card = n + 2 := by rw [card_insert_of_notMem heD, h2]
    have hD : ∀ e ∈ insert e₀ D, G'.fst (some e) ≠ none ∧ G'.snd (some e) ≠ none := fun e he' => by
      rcases mem_insert.1 he' with rfl | he'
      · exact hC _ (mem_insert_self _ _)
      · exact hC _ (mem_insert_of_mem (by simpa using he'))
    refine ⟨insert e₀ D, n + 1, insert_nonempty _ _, ?_, fun β α => ?_⟩
    · set Y : (E → Bool) → Option V → V → ℝ := fun s p => ((G'.contract x).ham b (tw s a) ^ n).mulVec (G'.Xv x p (tw s a)) with hY
      have hdeg : ∀ p i, Deg (insert e₀ D).card fun s => Y s p i := fun p i =>
        (deg_pow (G'.contract x) b a (deg_Xv G' x p a) n i).mono (by omega)
      have hsym : ∀ s, ∑ v, G'.Xv x (some x) (tw s a) v * Y s none v = ∑ v, G'.Xv x none (tw s a) v * Y s (some x) v := fun s => by
        change G'.Xv x (some x) (tw s a) ⬝ᵥ _ = G'.Xv x none (tw s a) ⬝ᵥ _
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_pow, ham_transpose, dotProduct_comm]
      have h1 : ∀ s, coeff (n + 1) (G'.Wser x b (tw s a)) = 200 / 27 * (∑ v, G'.Xv x (some x) (tw s a) v * Y s (some x) v) +
          (-75 / 32) * ∑ v, G'.Xv x none (tw s a) v * Y s none v := fun s => by
        have h4 : ∀ v, ((G'.contract x).ham b (tw s a) ^ n).mulVec (G'.hv x (tw s a)) v = -4 / 3 * Y s (some x) v + 3 / 4 * Y s none v := fun v => by
          have : G'.hv x (tw s a) = (-4 / 3 : ℝ) • G'.Xv x (some x) (tw s a) + (3 / 4 : ℝ) • G'.Xv x none (tw s a) := by
            funext v; rw [hv_eq]; rfl
          rw [this, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]; rfl
        rw [coeff_succ_Wser]
        have h5 : ∑ v, ((G'.contract x).ham 0 (tw s a) x v + G'.h2 x (tw s a) v) * ((G'.contract x).ham b (tw s a) ^ n).mulVec (G'.hv x (tw s a)) v =
            -100 / 27 * (∑ v, G'.Xv x (some x) (tw s a) v * Y s (some x) v) + 25 / 12 * (∑ v, G'.Xv x (some x) (tw s a) v * Y s none v) +
            -25 / 12 * (∑ v, G'.Xv x none (tw s a) v * Y s (some x) v) + 75 / 64 * ∑ v, G'.Xv x none (tw s a) v * Y s none v := by
          simp only [mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun v _ => ?_
          rw [h4, ham_h2_eq]; ring
        rw [h5, hsym]; ring
      simp only [h1]
      rw [hat_add, hat_mul, hat_mul, hat_none G' x hD a (hdeg none), mul_zero, add_zero]
      exact (mul_pos (by norm_num) (hat_dot_pos G' x ha
        (pos_pow _ hb (fun e => (ha e).le) (pos_Xv G' x (some x) fun e => (ha e).le) n) he heD h3)).ne'
    · have h1 : ∀ s, coeff (n + 1) (X * G'.Tr x b (tw s a) ((G'.contract x).ham β (tw s α))) =
          Matrix.trace ((G'.contract x).ham b (tw s a) ^ n * (G'.contract x).ham β (tw s α)) := fun s => by
        rw [coeff_succ_X_mul, Tr, coeff_trace_res]
      simp only [h1]
      exact deg_trace (G'.contract x) b a β α n _ (by omega)

end Multigraph

end IsoDos
