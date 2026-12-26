import IsoDos.Contract

/-!
# The rotation of the ends of the contracted edge
-/

open Finset

namespace IsoDos.Multigraph

variable {V E : Type*} [DecidableEq V]

/-- The rotation. -/
noncomputable def rot (x : V) : Matrix (Option V) (Option V) ℝ := Matrix.of fun p q => match q with
  | none => kk x p * tt x p
  | some v => kk x p * if cv x p = v then 1 else 0

theorem rot_none (x : V) (p : Option V) : rot x p none = kk x p * tt x p := rfl
theorem rot_some (x : V) (p : Option V) (v : V) : rot x p (some v) = kk x p * if cv x p = v then 1 else 0 := rfl

theorem rot_none_some (x w : V) : rot x none (some w) = kk x none * if x = w then 1 else 0 := rfl
theorem rot_some_some (x v w : V) : rot x (some v) (some w) = kk x (some v) * if v = w then 1 else 0 := rfl

theorem kk_tt_some (x v : V) : kk x (some v) * tt x (some v) = if v = x then -4 / 5 else 0 := by
  by_cases h : v = x <;> norm_num [kk, tt, h]

variable [Fintype V]

theorem rot_mul_transpose (x : V) : rot x * (rot x).transpose = 1 := by
  ext1 p q
  rw [Matrix.mul_apply, Fintype.sum_option]
  simp only [Matrix.transpose_apply, rot_none, rot_some]
  have h1 : ∑ v, kk x p * (if cv x p = v then (1 : ℝ) else 0) * (kk x q * if cv x q = v then 1 else 0) =
      kk x p * kk x q * if cv x p = cv x q then 1 else 0 := by
    rw [Finset.sum_eq_single (cv x p) (fun u _ hu => by simp [hu.symm]) (fun h => absurd (mem_univ _) h)]
    by_cases h : cv x p = cv x q
    · simp [h]
    · simp [h, Ne.symm h]
  rw [h1]
  cases p with
  | none =>
    cases q with
    | none => norm_num [kk, tt]
    | some w =>
      rw [Matrix.one_apply_ne (by simp)]
      by_cases h : w = x
      · subst h; norm_num [kk, tt]
      · simp [kk, tt, h, Ne.symm h]
  | some v =>
    cases q with
    | none =>
      rw [Matrix.one_apply_ne (by simp)]
      by_cases h : v = x
      · subst h; norm_num [kk, tt]
      · simp [kk, tt, h]
    | some w =>
      by_cases h : v = w
      · subst h
        by_cases h' : v = x
        · subst h'; norm_num [kk, tt]
        · simp [kk, tt, h']
      · rw [Matrix.one_apply_ne (by simpa using h)]
        by_cases h' : v = x
        · subst h'; simp [tt, h, Ne.symm h]
        · simp [tt, h, h']

theorem rot_transpose_mul (x : V) : (rot x).transpose * rot x = 1 := mul_eq_one_comm.1 (rot_mul_transpose x)

theorem conj_pow (x : V) (H : Matrix (Option V) (Option V) ℝ) (k : ℕ) :
    ((rot x).transpose * H * rot x) ^ k = (rot x).transpose * H ^ k * rot x := by
  induction k with
  | zero => rw [pow_zero, pow_zero, mul_one, rot_transpose_mul]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc _ = (rot x).transpose * H ^ k * (rot x * (rot x).transpose) * H * rot x := by simp only [mul_assoc]
      _ = _ := by rw [rot_mul_transpose, mul_one]; simp only [mul_assoc]

theorem trace_conj (x : V) (H K : Matrix (Option V) (Option V) ℝ) (k : ℕ) :
    Matrix.trace (((rot x).transpose * H * rot x) ^ k * ((rot x).transpose * K * rot x)) = Matrix.trace (H ^ k * K) := by
  rw [conj_pow]
  calc _ = Matrix.trace ((rot x).transpose * (H ^ k * (rot x * (rot x).transpose) * K * rot x)) := by simp only [mul_assoc]
    _ = _ := by
      rw [rot_mul_transpose, mul_one, Matrix.trace_mul_comm, mul_assoc, rot_mul_transpose, mul_one]

variable [Fintype E] (G' : Multigraph (Option V) (Option E)) (x : V)

/-- The weights in the rotated frame. -/
noncomputable def ahat (α' : Option E → ℝ) (e : E) : ℝ := kk x (G'.fst (some e)) * kk x (G'.snd (some e)) * α' (some e)

/-- The potential in the rotated frame. -/
noncomputable def bhat (x : V) (β' : Option V → ℝ) (r : ℝ) (v : V) : ℝ :=
  if v = x then 9 / 25 * β' (some x) + 16 / 25 * β' none + 24 / 25 * r else β' (some v)

theorem rot_ham (hj : G'.Joins none (some x) none) (β' : Option V → ℝ) (α' : Option E → ℝ) :
    (rot x).transpose * G'.ham β' α' * rot x =
      blk (16 / 25 * β' (some x) + 9 / 25 * β' none - 24 / 25 * α' none + G'.nu x (G'.ahat x α'))
        (fun v => (if v = x then 12 / 25 * (β' none - β' (some x)) - 7 / 25 * α' none else 0) + G'.hv x (G'.ahat x α') v)
        ((G'.contract x).ham (bhat x β' (α' none)) (G'.ahat x α')) := by
  have key : ∀ p q, ((rot x).transpose * G'.ham β' α' * rot x) p q = ∑ v, β' v * (rot x v p * rot x v q) +
      ∑ e, α' e * (rot x (G'.fst e) p * rot x (G'.snd e) q + rot x (G'.snd e) p * rot x (G'.fst e) q) := fun p q => by
    rw [← sum_ham G' β' α' fun i j => rot x i p * rot x j q]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hn : ∀ p q, rot x (G'.fst none) p * rot x (G'.snd none) q + rot x (G'.snd none) p * rot x (G'.fst none) q =
      rot x (some x) p * rot x none q + rot x none p * rot x (some x) q := fun p q => by
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]; ring
  have k0 : kk x none = 4 / 5 := rfl
  have t0 : tt x none = 3 / 4 := rfl
  have kx : kk x (some x) = 3 / 5 := by simp [kk]
  have tx : tt x (some x) = -4 / 3 := by simp [tt]
  have hb1 : ∀ w : V, ∑ v, β' (some v) * ((if v = x then -4 / 5 else 0) * (kk x (some v) * if v = w then 1 else 0)) =
      if w = x then -12 / 25 * β' (some x) else 0 := fun w => by
    rw [Finset.sum_eq_single x (fun u _ hu => by simp [hu]) (fun h => absurd (mem_univ _) h), kx]
    by_cases h : w = x
    · subst h; simp; ring
    · simp [h, Ne.symm h]
  ext1 p q
  rw [key, Fintype.sum_option, Fintype.sum_option, hn]
  cases p with
  | none =>
    cases q with
    | none =>
      simp only [rot_none, blk, Matrix.of_apply, nu, ahat, kk_tt_some]
      have h1 : ∑ v, β' (some v) * ((if v = x then (-4 / 5 : ℝ) else 0) * if v = x then -4 / 5 else 0) = 16 / 25 * β' (some x) := by
        rw [Finset.sum_eq_single x (fun u _ hu => by simp [hu]) (fun h => absurd (mem_univ _) h)]
        simp; ring
      have h2 : ∑ e, α' (some e) * (kk x (G'.fst (some e)) * tt x (G'.fst (some e)) * (kk x (G'.snd (some e)) * tt x (G'.snd (some e))) +
          kk x (G'.snd (some e)) * tt x (G'.snd (some e)) * (kk x (G'.fst (some e)) * tt x (G'.fst (some e)))) =
          ∑ e, kk x (G'.fst (some e)) * kk x (G'.snd (some e)) * α' (some e) * (2 * (tt x (G'.fst (some e)) * tt x (G'.snd (some e)))) :=
        sum_congr rfl fun e _ => by ring
      rw [h1, h2, k0, t0]; simp; ring
    | some w =>
      simp only [rot_none, rot_none_some, rot_some_some, blk, Matrix.of_apply, hv, ahat, kk_tt_some]
      simp only [rot_some, ite_true]
      have h2 : ∑ e, α' (some e) * (kk x (G'.fst (some e)) * tt x (G'.fst (some e)) * (kk x (G'.snd (some e)) * if cv x (G'.snd (some e)) = w then 1 else 0) +
          kk x (G'.snd (some e)) * tt x (G'.snd (some e)) * (kk x (G'.fst (some e)) * if cv x (G'.fst (some e)) = w then 1 else 0)) =
          ∑ e, kk x (G'.fst (some e)) * kk x (G'.snd (some e)) * α' (some e) * (tt x (G'.snd (some e)) * (if cv x (G'.fst (some e)) = w then 1 else 0) +
            tt x (G'.fst (some e)) * if cv x (G'.snd (some e)) = w then 1 else 0) :=
        sum_congr rfl fun e _ => by ring
      rw [h2, hb1, k0, t0, kx]
      by_cases h : w = x
      · subst h; simp; ring
      · simp [h, Ne.symm h]
  | some v =>
    cases q with
    | none =>
      simp only [rot_none, rot_none_some, rot_some_some, blk, Matrix.of_apply, hv, ahat, kk_tt_some]
      simp only [rot_some, ite_true]
      have h2 : ∑ e, α' (some e) * (kk x (G'.fst (some e)) * (if cv x (G'.fst (some e)) = v then 1 else 0) * (kk x (G'.snd (some e)) * tt x (G'.snd (some e))) +
          kk x (G'.snd (some e)) * (if cv x (G'.snd (some e)) = v then 1 else 0) * (kk x (G'.fst (some e)) * tt x (G'.fst (some e)))) =
          ∑ e, kk x (G'.fst (some e)) * kk x (G'.snd (some e)) * α' (some e) * (tt x (G'.snd (some e)) * (if cv x (G'.fst (some e)) = v then 1 else 0) +
            tt x (G'.fst (some e)) * if cv x (G'.snd (some e)) = v then 1 else 0) :=
        sum_congr rfl fun e _ => by ring
      have h3 : ∑ u, β' (some u) * (kk x (some u) * (if u = v then 1 else 0) * if u = x then -4 / 5 else 0) =
          if v = x then -12 / 25 * β' (some x) else 0 := by
        rw [← hb1 v]; exact sum_congr rfl fun u _ => by ring
      rw [h2, h3, k0, t0, kx]
      by_cases h : v = x
      · subst h; simp; ring
      · simp [h, Ne.symm h]
    | some w =>
      simp only [rot_none_some, rot_some_some, blk, Matrix.of_apply, ahat, contract_ham, ite_and_mul]
      simp only [rot_some]
      have h2 : ∑ e, α' (some e) * (kk x (G'.fst (some e)) * (if cv x (G'.fst (some e)) = v then 1 else 0) * (kk x (G'.snd (some e)) * if cv x (G'.snd (some e)) = w then 1 else 0) +
          kk x (G'.snd (some e)) * (if cv x (G'.snd (some e)) = v then 1 else 0) * (kk x (G'.fst (some e)) * if cv x (G'.fst (some e)) = w then 1 else 0)) =
          ∑ e, kk x (G'.fst (some e)) * kk x (G'.snd (some e)) * α' (some e) * ((if cv x (G'.fst (some e)) = v then 1 else 0) * (if cv x (G'.snd (some e)) = w then 1 else 0) +
            (if cv x (G'.snd (some e)) = v then 1 else 0) * if cv x (G'.fst (some e)) = w then 1 else 0) :=
        sum_congr rfl fun e _ => by ring
      have h3 : ∑ u, β' (some u) * (kk x (some u) * (if u = v then 1 else 0) * (kk x (some u) * if u = w then 1 else 0)) =
          if v = w then β' (some v) * kk x (some v) ^ 2 else 0 := by
        rw [Finset.sum_eq_single v (fun u _ hu => by simp [hu]) (fun h => absurd (mem_univ _) h)]
        by_cases h : v = w
        · subst h; simp only [ite_true]; ring
        · simp [h]
      rw [h2, h3, k0, kx, bhat]
      by_cases h : v = w
      · subst h
        by_cases h' : v = x
        · subst h'; simp [kk]; ring
        · simp [kk, h', Ne.symm h']
      · by_cases h' : v = x
        · subst h'; simp [h]
        · simp [h, Ne.symm h']

end IsoDos.Multigraph
