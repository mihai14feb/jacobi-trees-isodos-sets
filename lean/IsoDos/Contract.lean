import IsoDos.Block
import IsoDos.Signs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# The contraction of an edge: algebra

`G'` is a graph with vertex set `Option V` and edge set `Option E`; the edge `none` joins `some x` and `none`. The contracted graph has vertex
set `V` and edge set `E`. The two ends of the contracted edge are rotated by the angle with cosine `3/5` and sine `4/5`.
-/

open Finset PowerSeries

namespace IsoDos.Multigraph

variable {V E : Type*} [DecidableEq V]

/-- The contraction map on vertices. -/
def cv (x : V) (p : Option V) : V := p.getD x

omit [DecidableEq V] in
@[simp] theorem cv_none (x : V) : cv x none = x := rfl
omit [DecidableEq V] in
@[simp] theorem cv_some (x v : V) : cv x (some v) = v := rfl

/-- The contracted graph. -/
def contract (G' : Multigraph (Option V) (Option E)) (x : V) : Multigraph V E := ⟨fun e => cv x (G'.fst (some e)), fun e => cv x (G'.snd (some e))⟩

omit [DecidableEq V] in
@[simp] theorem contract_fst (G' : Multigraph (Option V) (Option E)) (x : V) (e : E) : (G'.contract x).fst e = cv x (G'.fst (some e)) := rfl
omit [DecidableEq V] in
@[simp] theorem contract_snd (G' : Multigraph (Option V) (Option E)) (x : V) (e : E) : (G'.contract x).snd e = cv x (G'.snd (some e)) := rfl

/-- The ratio of the two components at a vertex. -/
noncomputable def tt (x : V) : Option V → ℝ
  | none => 3 / 4
  | some v => if v = x then -4 / 3 else 0

/-- The component along the contracted vertex. -/
noncomputable def kk (x : V) : Option V → ℝ
  | none => 4 / 5
  | some v => if v = x then 3 / 5 else 1

theorem contract_ham [Fintype E] (G' : Multigraph (Option V) (Option E)) (x : V) (b : V → ℝ) (a : E → ℝ) (i j : V) : (G'.contract x).ham b a i j =
    (if i = j then b i else 0) + ∑ e, a e * ((if cv x (G'.fst (some e)) = i ∧ cv x (G'.snd (some e)) = j then 1 else 0) +
      if cv x (G'.snd (some e)) = i ∧ cv x (G'.fst (some e)) = j then 1 else 0) := rfl

theorem kk_ne_zero (x : V) (p : Option V) : kk x p ≠ 0 := by
  cases p with
  | none => norm_num [kk]
  | some v => by_cases h : v = x <;> norm_num [kk, h]

theorem tt_mul (x w : V) (p : Option V) : tt x p * (if cv x p = w then 1 else 0) = tt x p * if w = x then 1 else 0 := by
  cases p with
  | none =>
    by_cases h : x = w
    · subst h; simp
    · simp [h, Ne.symm h]
  | some v =>
    by_cases h : v = x
    · subst h; simp [eq_comm]
    · simp [tt, h]

theorem ite_and_mul (p q : Prop) [Decidable p] [Decidable q] : (if p ∧ q then (1 : ℝ) else 0) = (if p then 1 else 0) * if q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem ite_eq_mul (p : Prop) [Decidable p] (r : ℝ) : (if p then r else 0) = r * if p then 1 else 0 := by
  by_cases hp : p <;> simp [hp]

variable [Fintype E] (G' : Multigraph (Option V) (Option E)) (x : V)

/-- The corner of the rotated matrix. -/
noncomputable def nu (a : E → ℝ) : ℝ := ∑ e, a e * (2 * (tt x (G'.fst (some e)) * tt x (G'.snd (some e))))

/-- The border of the rotated matrix. -/
noncomputable def hv (a : E → ℝ) (v : V) : ℝ := ∑ e, a e * (tt x (G'.snd (some e)) * (if cv x (G'.fst (some e)) = v then 1 else 0) +
  tt x (G'.fst (some e)) * if cv x (G'.snd (some e)) = v then 1 else 0)

/-- The border with the squares of the ratios. -/
noncomputable def h2 (a : E → ℝ) (v : V) : ℝ := ∑ e, a e * (tt x (G'.snd (some e)) ^ 2 * (if cv x (G'.fst (some e)) = v then 1 else 0) +
  tt x (G'.fst (some e)) ^ 2 * if cv x (G'.snd (some e)) = v then 1 else 0)

/-- The weights multiplied by the sum of the two ratios. -/
noncomputable def atau (a : E → ℝ) (e : E) : ℝ := a e * (tt x (G'.fst (some e)) + tt x (G'.snd (some e)))

theorem nu_add (a a' : E → ℝ) : G'.nu x (a + a') = G'.nu x a + G'.nu x a' := by simp [nu, add_mul, sum_add_distrib]
theorem nu_smul (r : ℝ) (a : E → ℝ) : G'.nu x (r • a) = r * G'.nu x a := by simp [nu, mul_sum, mul_assoc]
theorem hv_add (a a' : E → ℝ) (v : V) : G'.hv x (a + a') v = G'.hv x a v + G'.hv x a' v := by simp [hv, add_mul, sum_add_distrib]
theorem hv_smul (r : ℝ) (a : E → ℝ) (v : V) : G'.hv x (r • a) v = r * G'.hv x a v := by simp only [hv, mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem ham_atau (a : E → ℝ) (u v : V) : (G'.contract x).ham 0 (G'.atau x a) u v =
    G'.hv x a u * (if v = x then 1 else 0) + (if u = x then 1 else 0) * G'.hv x a v := by
  simp only [contract_ham, Pi.zero_apply, ite_self, zero_add, hv, sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [ite_and_mul, ite_and_mul]
  simp only [atau]
  have f1 := tt_mul x u (G'.fst (some e))
  have f2 := tt_mul x v (G'.fst (some e))
  have f3 := tt_mul x v (G'.snd (some e))
  have f4 := tt_mul x u (G'.snd (some e))
  linear_combination a e * ((if cv x (G'.snd (some e)) = v then 1 else 0) * f1 + (if cv x (G'.snd (some e)) = u then 1 else 0) * f2 +
    (if cv x (G'.fst (some e)) = u then 1 else 0) * f3 + (if cv x (G'.fst (some e)) = v then 1 else 0) * f4)

theorem hv_atau (a : E → ℝ) (v : V) : G'.hv x (G'.atau x a) v = G'.h2 x a v + G'.nu x a * if v = x then 1 else 0 := by
  simp only [hv, h2, nu, atau, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  have f1 := tt_mul x v (G'.fst (some e))
  have f3 := tt_mul x v (G'.snd (some e))
  linear_combination a e * (tt x (G'.snd (some e)) * f1 + tt x (G'.fst (some e)) * f3)

variable [Fintype V]

/-- The matrix of the contracted graph. -/
noncomputable abbrev cham (b : V → ℝ) (a : E → ℝ) : Matrix V V ℝ := (G'.contract x).ham b a

/-- The resolvent applied to the border. -/
noncomputable abbrev rv (b : V → ℝ) (a : E → ℝ) : V → ℝ⟦X⟧ := rvec (G'.hv x a) (G'.cham x b a)

/-- The coefficient of the rotation angle. -/
noncomputable def Wser (b : V → ℝ) (a : E → ℝ) : ℝ⟦X⟧ := -C (G'.nu x (G'.atau x a)) - 2 * C (G'.hv x a x) -
  2 * X * ∑ v, C ((G'.contract x).ham 0 a x v + G'.h2 x a v) * G'.rv x b a v

/-- The trace against the resolvent. -/
noncomputable def Tr (b : V → ℝ) (a : E → ℝ) (K : Matrix V V ℝ) : ℝ⟦X⟧ := Matrix.trace (res (G'.cham x b a) * K.map C)

/-- The quadratic form at the vector `rv`. -/
noncomputable def Qd (b : V → ℝ) (a : E → ℝ) (K : Matrix V V ℝ) : ℝ⟦X⟧ := ∑ u, ∑ v, C (K u v) * (G'.rv x b a u * G'.rv x b a v)

/-- The part of lower order. -/
noncomputable def F1 (b : V → ℝ) (a : E → ℝ) (α : E → ℝ) (K : Matrix V V ℝ) : ℝ⟦X⟧ := C (G'.nu x α) + 2 * X * ∑ v, C (G'.hv x α v) * G'.rv x b a v +
  (1 - X * C (G'.nu x a) - X ^ 2 * ∑ v, C (G'.hv x a v) * G'.rv x b a v) * G'.Tr x b a K + X ^ 2 * G'.Qd x b a K

theorem Tr_add (b : V → ℝ) (a : E → ℝ) (K K' : Matrix V V ℝ) : G'.Tr x b a (K + K') = G'.Tr x b a K + G'.Tr x b a K' := by
  have : (K + K').map (C : ℝ →+* ℝ⟦X⟧) = K.map C + K'.map C := by ext1 i j; simp
  rw [Tr, this, mul_add, Matrix.trace_add]; rfl

theorem Tr_smul (b : V → ℝ) (a : E → ℝ) (r : ℝ) (K : Matrix V V ℝ) : G'.Tr x b a (r • K) = C r * G'.Tr x b a K := by
  have : (r • K).map (C : ℝ →+* ℝ⟦X⟧) = C r • K.map C := by ext1 i j; simp
  rw [Tr, this, Matrix.mul_smul, Matrix.trace_smul]; rfl

theorem Qd_add (b : V → ℝ) (a : E → ℝ) (K K' : Matrix V V ℝ) : G'.Qd x b a (K + K') = G'.Qd x b a K + G'.Qd x b a K' := by
  simp [Qd, add_mul, sum_add_distrib]

theorem Qd_smul (b : V → ℝ) (a : E → ℝ) (r : ℝ) (K : Matrix V V ℝ) : G'.Qd x b a (r • K) = C r * G'.Qd x b a K := by
  simp [Qd, mul_sum, mul_assoc]

theorem Tr_atau (b : V → ℝ) (a : E → ℝ) : G'.Tr x b a ((G'.contract x).ham 0 (G'.atau x a)) = 2 * G'.rv x b a x := by
  have hs := fun i j => res_symm ((G'.contract x).ham_transpose b a) i j
  simp only [Tr, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply, ham_atau, map_add, map_mul, mul_add, sum_add_distrib]
  have h1 : ∑ u, ∑ v, res (G'.cham x b a) u v * (C (G'.hv x a v) * C (if u = x then (1 : ℝ) else 0)) = G'.rv x b a x := by
    rw [Finset.sum_eq_single x (fun u _ hu => by simp [hu]) (fun h => absurd (mem_univ _) h)]
    simp [rv, rvec]
  have h2 : ∑ u, ∑ v, res (G'.cham x b a) u v * (C (if v = x then (1 : ℝ) else 0) * C (G'.hv x a u)) = G'.rv x b a x := by
    rw [sum_comm, Finset.sum_eq_single x (fun u _ hu => by simp [hu]) (fun h => absurd (mem_univ _) h)]
    simp only [rv, rvec, ite_true, map_one, one_mul]
    exact sum_congr rfl fun u _ => by rw [hs]
  rw [h1, h2]; ring

theorem Qd_atau (b : V → ℝ) (a : E → ℝ) : G'.Qd x b a ((G'.contract x).ham 0 (G'.atau x a)) =
    2 * (∑ v, C (G'.hv x a v) * G'.rv x b a v) * G'.rv x b a x := by
  simp only [Qd, ham_atau, map_add, map_mul, add_mul, sum_add_distrib]
  have h1 : ∑ u, ∑ v, C (G'.hv x a u) * C (if v = x then (1 : ℝ) else 0) * (G'.rv x b a u * G'.rv x b a v) =
      (∑ v, C (G'.hv x a v) * G'.rv x b a v) * G'.rv x b a x := by
    rw [sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single x (fun v _ hv => by simp [hv]) (fun h => absurd (mem_univ _) h)]
    simp; ring
  have h2 : ∑ u, ∑ v, C (if u = x then (1 : ℝ) else 0) * C (G'.hv x a v) * (G'.rv x b a u * G'.rv x b a v) =
      (∑ v, C (G'.hv x a v) * G'.rv x b a v) * G'.rv x b a x := by
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single x (fun v _ hv => by simp [hv]) (fun h => absurd (mem_univ _) h)]
    simp; ring
  rw [h1, h2]; ring

theorem rv_x (b : V → ℝ) (a : E → ℝ) : G'.rv x b a x =
    C (G'.hv x a x) + X * (C (b x) * G'.rv x b a x + ∑ v, C ((G'.contract x).ham 0 a x v) * G'.rv x b a v) := by
  conv_lhs => rw [rv, rvec_eq]
  congr 2
  have h1 : ∀ v, C (G'.cham x b a x v) * rvec (G'.hv x a) (G'.cham x b a) v =
      (if x = v then C (b x) * G'.rv x b a v else 0) + C ((G'.contract x).ham 0 a x v) * G'.rv x b a v := fun v => by
    rw [cham, ham_apply, ham_apply, map_add, add_mul]
    by_cases h : x = v <;> simp [h, rv]
  rw [sum_congr rfl fun v _ => h1 v, sum_add_distrib]
  simp

/-- **The identity for the contraction.** -/
theorem key_identity (b : V → ℝ) (a : E → ℝ) (β : V → ℝ) (α : E → ℝ) (p η B : ℝ) :
    C (η + G'.nu x (α + (-p) • G'.atau x a)) +
      2 * X * ∑ v, C ((if v = x then (b x - B) * p else 0) + G'.hv x (α + (-p) • G'.atau x a) v) * G'.rv x b a v +
      qser (B + G'.nu x a) (G'.hv x a) (G'.cham x b a) * G'.Tr x b a ((G'.contract x).ham β (α + (-p) • G'.atau x a)) +
      X ^ 2 * G'.Qd x b a ((G'.contract x).ham β (α + (-p) • G'.atau x a)) =
    C η + C p * G'.Wser x b a + G'.F1 x b a α ((G'.contract x).ham β α) - X * C B * G'.Tr x b a ((G'.contract x).ham β α) := by
  have hK : (G'.contract x).ham β (α + (-p) • G'.atau x a) = (G'.contract x).ham β α + (-p) • (G'.contract x).ham 0 (G'.atau x a) := by
    rw [← ham_smul, ← ham_add, smul_zero, add_zero]
  rw [hK, Tr_add, Tr_smul, Qd_add, Qd_smul, Tr_atau, Qd_atau, nu_add, nu_smul, qser]
  have hL : ∑ v, C ((if v = x then (b x - B) * p else 0) + G'.hv x (α + (-p) • G'.atau x a) v) * G'.rv x b a v =
      (C (b x) - C B) * C p * G'.rv x b a x + ∑ v, C (G'.hv x α v) * G'.rv x b a v -
        C p * (∑ v, C (G'.h2 x a v) * G'.rv x b a v + C (G'.nu x a) * G'.rv x b a x) := by
    have h1 : ∀ v, C ((if v = x then (b x - B) * p else 0) + G'.hv x (α + (-p) • G'.atau x a) v) * G'.rv x b a v =
        (if v = x then (C (b x) - C B) * C p * G'.rv x b a v else 0) + C (G'.hv x α v) * G'.rv x b a v -
          (C p * (C (G'.h2 x a v) * G'.rv x b a v) + if v = x then C p * (C (G'.nu x a) * G'.rv x b a v) else 0) := fun v => by
      rw [hv_add, hv_smul, hv_atau]
      by_cases h : v = x <;> simp [h] <;> ring
    rw [sum_congr rfl fun v _ => h1 v, sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum]
    simp; ring
  rw [hL]
  have hr := G'.rv_x x b a
  have hW : ∑ v, C ((G'.contract x).ham 0 a x v + G'.h2 x a v) * G'.rv x b a v =
      ∑ v, C ((G'.contract x).ham 0 a x v) * G'.rv x b a v + ∑ v, C (G'.h2 x a v) * G'.rv x b a v := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun v _ => by rw [map_add, add_mul]
  rw [Wser, F1, hW]
  simp only [map_add, map_neg, map_mul]
  change _ + (1 - X * _ - X ^ 2 * ∑ v, C (G'.hv x a v) * G'.rv x b a v) * _ + _ = _
  linear_combination (-2 * C p) * hr

end IsoDos.Multigraph
