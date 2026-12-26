import IsoDos.Partners
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The inverse problem for a path

`path_forward`: the characteristic polynomial `P` of a path with positive squared weights has only real and simple zeros, and the polynomial of the path
without its last vertex has the sign of the derivative of `P` at these zeros.

`path_inverse`: every pair of polynomials with these properties comes from a path with positive squared weights.
-/

open Finset Polynomial

namespace IsoDos

/-- The monic polynomial with the simple zeros `S`. -/
noncomputable abbrev nod (S : Finset ℝ) : ℝ[X] := Lagrange.nodal S id

theorem nod_erase {S : Finset ℝ} {l : ℝ} (hl : l ∈ S) : nod S = (X - C l) * nod (S.erase l) := Lagrange.nodal_eq_mul_nodal_erase hl

theorem eval_nod_erase_ne {S : Finset ℝ} {l : ℝ} : (nod (S.erase l)).eval l ≠ 0 :=
  Lagrange.eval_nodal_not_at_node fun i hi => (ne_of_mem_erase hi).symm

theorem eval_deriv_nod {S : Finset ℝ} {l : ℝ} (hl : l ∈ S) : (derivative (nod S)).eval l = (nod (S.erase l)).eval l :=
  Lagrange.eval_nodal_derivative_eval_node_eq (v := id) hl

theorem nod_eq (S : Finset ℝ) : nod S = ∏ l ∈ S, (X - C l) := Lagrange.nodal_eq S id

theorem eval_nod_mem {S : Finset ℝ} {l : ℝ} (hl : l ∈ S) : (nod S).eval l = 0 := Lagrange.eval_nodal_at_node (v := id) hl

theorem deg_C_mul_le (r : ℝ) (p : ℝ[X]) : (C r * p).degree ≤ p.degree := by
  by_cases h : r = 0
  · simp [h]
  · rw [degree_C_mul h]

/-- Partial fractions. -/
theorem partial_fractions {S : Finset ℝ} {Q : ℝ[X]} (hQ : Q.degree < #S) : Q = ∑ l ∈ S, C (Q.eval l / (derivative (nod S)).eval l) * nod (S.erase l) := by
  refine eq_of_degrees_lt_of_eval_finset_eq S hQ ?_ fun x hx => ?_
  · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun l hl => ?_)
    refine (deg_C_mul_le _ _).trans_lt ?_
    rw [Lagrange.degree_nodal, card_erase_of_mem hl]
    exact_mod_cast Nat.sub_lt (card_pos.2 ⟨l, hl⟩) one_pos
  · rw [eval_finsetSum, sum_eq_single_of_mem x hx fun l hl hlx => ?_]
    · rw [eval_mul, eval_C, eval_deriv_nod hx, div_mul_cancel₀ _ eval_nod_erase_ne]
    · rw [eval_mul, eval_nod_mem (mem_erase.2 ⟨hlx.symm, hx⟩), mul_zero]

/-- The two zero sets interlace. The polynomial `(α X - β) A - Q` has only real and simple zeros if `A` has the simple zeros `S` and `Q` has the sign of
the derivative of `A` on `S`. -/
theorem interlace {S : Finset ℝ} {Q : ℝ[X]} (hQ : Q.degree < #S) (hs : ∀ l ∈ S, 0 < Q.eval l * (derivative (nod S)).eval l) {α β : ℝ} (hα : 0 ≤ α)
    (hF : (C α * X - C β) * nod S - Q ≠ 0) :
    ∃ T : Finset ℝ, (C α * X - C β) * nod S - Q = C ((C α * X - C β) * nod S - Q).leadingCoeff * nod T ∧
      ∀ m ∈ T, 0 < (derivative ((C α * X - C β) * nod S - Q)).eval m * (nod S).eval m := by
  set F := (C α * X - C β) * nod S - Q with hFdef
  set w : ℝ → ℝ := fun l => Q.eval l / (derivative (nod S)).eval l with hw
  have hw0 : ∀ l ∈ S, 0 < w l := fun l hl => by
    have h1 := hs l hl
    have h2 : (derivative (nod S)).eval l ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact lt_irrefl _ h1
    have h3 : w l = Q.eval l * (derivative (nod S)).eval l / (derivative (nod S)).eval l ^ 2 := by rw [hw]; field_simp
    rw [h3]; positivity
  have hQw : Q = ∑ l ∈ S, C (w l) * nod (S.erase l) := partial_fractions hQ
  -- the zeros are real
  have hreal : ∀ z : ℂ, aeval z F = 0 → z.im = 0 := fun z hz => by
    by_contra him
    have h1 : ∀ l ∈ S, aeval z (nod S) = (z - l) * aeval z (nod (S.erase l)) := fun l hl => by
      rw [nod_erase hl, map_mul, map_sub, aeval_X, aeval_C]; rfl
    have h2 : (α * z - β) * aeval z (nod S) = ∑ l ∈ S, (w l : ℂ) * aeval z (nod (S.erase l)) := by
      have h3 : aeval z F = (α * z - β) * aeval z (nod S) - ∑ l ∈ S, (w l : ℂ) * aeval z (nod (S.erase l)) := by
        rw [hFdef, map_sub, map_mul]
        conv_lhs => rw [hQw]
        simp only [map_sum, map_mul, map_sub, aeval_X, aeval_C]; rfl
      rw [hz] at h3; exact (sub_eq_zero.1 h3.symm)
    have h4 : (α * z - β) * (Complex.normSq (aeval z (nod S)) : ℂ) = ∑ l ∈ S, (w l * Complex.normSq (aeval z (nod (S.erase l))) : ℂ) * (starRingEnd ℂ z - l) := by
      rw [← Complex.mul_conj, ← mul_assoc, h2, sum_mul]
      refine sum_congr rfl fun l hl => ?_
      rw [← Complex.mul_conj, h1 l hl, map_mul, map_sub, Complex.conj_ofReal]; ring
    have h5 := congrArg Complex.im h4
    rw [Complex.im_sum] at h5
    have h6 : ∀ l ∈ S, ((w l * Complex.normSq (aeval z (nod (S.erase l))) : ℂ) * (starRingEnd ℂ z - l)).im =
        -z.im * (w l * Complex.normSq (aeval z (nod (S.erase l)))) := fun l _ => by
      rw [← Complex.ofReal_mul, Complex.im_ofReal_mul]; simp; ring
    rw [sum_congr rfl h6, ← mul_sum] at h5
    have h7 : ((α * z - β) * (Complex.normSq (aeval z (nod S)) : ℂ)).im = z.im * (α * Complex.normSq (aeval z (nod S))) := by
      rw [mul_comm, Complex.im_ofReal_mul]; simp; ring
    rw [h7] at h5
    have h8 : z.im * (α * Complex.normSq (aeval z (nod S)) + ∑ l ∈ S, w l * Complex.normSq (aeval z (nod (S.erase l)))) = 0 := by linear_combination h5
    have h9 := (mul_eq_zero.1 h8).resolve_left him
    have hne : ∀ T : Finset ℝ, aeval z (nod T) ≠ 0 := fun T => by
      rw [nod_eq, map_prod]
      refine prod_ne_zero_iff.2 fun l _ h => him ?_
      rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at h
      rw [h]; exact Complex.ofReal_im _
    have h10 : 0 ≤ α * Complex.normSq (aeval z (nod S)) := mul_nonneg hα (Complex.normSq_nonneg _)
    have h11 : ∀ l ∈ S, 0 < w l * Complex.normSq (aeval z (nod (S.erase l))) := fun l hl => mul_pos (hw0 l hl) (Complex.normSq_pos.2 (hne _))
    have h12 : 0 ≤ ∑ l ∈ S, w l * Complex.normSq (aeval z (nod (S.erase l))) := sum_nonneg fun l hl => (h11 l hl).le
    have hS : S = ∅ := by
      by_contra hS
      have := sum_pos h11 (nonempty_iff_ne_empty.2 hS)
      linarith
    subst hS
    have h13 : α = 0 := by
      have h14 : α * Complex.normSq (aeval z (nod ∅)) = 0 := by linarith
      exact (mul_eq_zero.1 h14).resolve_right (Complex.normSq_pos.2 (hne _)).ne'
    have hQ0 : Q = 0 := by rw [hQw, sum_empty]
    apply hF
    have h15 : F = -C β := by rw [hFdef, hQ0, h13]; simp [nod]
    rw [h15, map_neg, aeval_C, neg_eq_zero] at hz
    have h16 : β = 0 := Complex.ofReal_eq_zero.1 hz
    rw [h15, h16]; simp
  -- the derivative
  have hder : ∀ m, F.eval m = 0 → 0 < (derivative F).eval m * (nod S).eval m := fun m hm => by
    have h1 : derivative (nod S) * Q - derivative Q * nod S = ∑ l ∈ S, C (w l) * nod (S.erase l) ^ 2 := by
      conv_lhs => rw [hQw]
      rw [derivative_sum, mul_sum, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun l hl => ?_
      rw [nod_erase hl]
      simp only [derivative_mul, derivative_sub, derivative_X, derivative_C]
      ring
    have h2 := congrArg (eval m) h1
    rw [eval_finsetSum] at h2
    simp only [eval_sub, eval_mul, eval_pow, eval_C] at h2
    have h3 : (α * m - β) * (nod S).eval m = Q.eval m := by
      rw [hFdef] at hm; simp only [eval_sub, eval_mul, eval_C, eval_X] at hm; linarith
    have h4 : (derivative F).eval m = α * (nod S).eval m + (α * m - β) * (derivative (nod S)).eval m - (derivative Q).eval m := by
      rw [hFdef]; simp [derivative_mul]
    have h5 : (derivative F).eval m * (nod S).eval m = α * (nod S).eval m ^ 2 + ∑ l ∈ S, w l * (nod (S.erase l)).eval m ^ 2 := by
      rw [h4, ← h2, ← h3]; ring
    rw [h5]
    have h6 : 0 ≤ ∑ l ∈ S, w l * (nod (S.erase l)).eval m ^ 2 := sum_nonneg fun l hl => mul_nonneg (hw0 l hl).le (sq_nonneg _)
    by_cases hmS : m ∈ S
    · have h7 : 0 < w m * (nod (S.erase m)).eval m ^ 2 := by have := hw0 m hmS; have := eval_nod_erase_ne (S := S) (l := m); positivity
      have h8 := single_le_sum (f := fun l => w l * (nod (S.erase l)).eval m ^ 2) (fun l hl => mul_nonneg (hw0 l hl).le (sq_nonneg _)) hmS
      have : 0 ≤ α * (nod S).eval m ^ 2 := by positivity
      linarith
    · have h7 : ∀ l ∈ S, 0 < w l * (nod (S.erase l)).eval m ^ 2 := fun l hl => by
        have h8 : (nod (S.erase l)).eval m ≠ 0 := Lagrange.eval_nodal_not_at_node fun i hi h => hmS (h ▸ mem_of_mem_erase hi)
        have := hw0 l hl; positivity
      have h8 : (nod S).eval m ≠ 0 := Lagrange.eval_nodal_not_at_node fun i hi h => hmS (h ▸ hi)
      rcases hα.eq_or_lt with h9 | h9
      · rcases S.eq_empty_or_nonempty with h10 | h10
        · exfalso
          have hQ0 : Q = 0 := by rw [hQw, h10, sum_empty]
          apply hF
          rw [hQ0, eval_zero] at h3
          have h11 : β = 0 := by
            have := (mul_eq_zero.1 h3).resolve_right h8
            rw [← h9] at this; linarith
          rw [hFdef, hQ0, ← h9, h11]; simp
        · have := sum_pos h7 h10
          rw [← h9]; linarith
      · have : 0 < α * (nod S).eval m ^ 2 := by positivity
        linarith
  have hsplit : F.Splits := (IsAlgClosed.splits (F.map (algebraMap ℝ ℂ))).of_splits_algebraMap fun z hz => by
    have h1 := hreal z ((mem_rootSet'.1 hz).2)
    exact ⟨z.re, Complex.ext rfl h1.symm⟩
  have hnd : F.roots.Nodup := by
    refine Multiset.nodup_iff_count_le_one.2 fun m => ?_
    rw [count_roots]
    by_contra h
    push Not at h
    have h1 := (one_lt_rootMultiplicity_iff_isRoot hF).1 h
    have h2 := hder m h1.1
    rw [show (derivative F).eval m = 0 from h1.2, zero_mul] at h2
    exact lt_irrefl _ h2
  refine ⟨F.roots.toFinset, ?_, fun m hm => hder m ((mem_roots hF).1 (Multiset.mem_toFinset.1 hm))⟩
  conv_lhs => rw [hsplit.eq_prod_roots]
  rw [nod_eq, Finset.prod, Multiset.toFinset_val, hnd.dedup]

/-- A polynomial of degree one less can be reached by a shift. -/
theorem exists_shift {A L : ℝ[X]} (hA : A.Monic) (hL : L.Monic) {N : ℕ} (hAN : A.natDegree = N) (hLN : L.natDegree = N + 1) :
    ∃ β : ℝ, ((X - C β) * A - L).degree < (N : WithBot ℕ) := by
  refine ⟨(X * A - L).coeff N, (degree_lt_iff_coeff_zero _ _).2 fun m hm => ?_⟩
  have h1 : ∀ k : ℝ, ((X - C k) * A - L).coeff m = (X * A - L).coeff m - k * A.coeff m := fun k => by
    rw [show (X - C k) * A - L = (X * A - L) - C k * A by ring, coeff_sub, coeff_C_mul]
  rw [h1]
  rcases Nat.eq_or_lt_of_le hm with h | h
  · have h2 : A.coeff N = 1 := by rw [← hAN]; exact hA
    rw [← h, h2, mul_one, sub_self]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [coeff_eq_zero_of_natDegree_lt (p := A) (n := k + 1) (by omega), mul_zero, sub_zero, coeff_sub, coeff_X_mul]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with h3 | h3
    · have h2 : A.coeff k = 1 := by rw [← h3, ← hAN]; exact hA
      have h4 : L.coeff (k + 1) = 1 := by rw [← h3, ← hLN]; exact hL
      rw [h2, h4, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (p := A) (by omega), coeff_eq_zero_of_natDegree_lt (p := L) (by omega), sub_zero]

section path

theorem pathPoly_succ (b w : ℕ → ℝ) (n : ℕ) : pathPoly b w (n + 1) = (X - C (b n)) * pathPoly b w n - C (w n) * pathInit b w n := by
  cases n with
  | zero => simp [pathPoly, pathInit]
  | succ n => rfl

theorem pathPoly_congr {b b' w w' : ℕ → ℝ} : ∀ {n : ℕ}, (∀ j < n, b j = b' j) → (∀ j < n, 1 ≤ j → w j = w' j) → pathPoly b w n = pathPoly b' w' n
  | 0, _, _ => rfl
  | 1, hb, _ => by simp [pathPoly, hb 0 one_pos]
  | n + 2, hb, hw => by
    rw [pathPoly, pathPoly, hb _ (Nat.lt_succ_self _), hw _ (Nat.lt_succ_self _) (by omega), pathPoly_congr (fun j hj => hb j (by omega)) fun j hj => hw j (by omega),
      pathPoly_congr (n := n) (fun j hj => hb j (by omega)) fun j hj => hw j (by omega)]

theorem pathInit_congr {b b' w w' : ℕ → ℝ} {n : ℕ} (hb : ∀ j < n, b j = b' j) (hw : ∀ j < n, 1 ≤ j → w j = w' j) : pathInit b w n = pathInit b' w' n := by
  cases n with
  | zero => rfl
  | succ n => exact pathPoly_congr (fun j hj => hb j (by omega)) fun j hj => hw j (by omega)

theorem degree_pathInit (b w : ℕ → ℝ) (n : ℕ) : (pathInit b w n).degree < n := by
  cases n with
  | zero => simp [pathInit]
  | succ n => exact (degree_le_of_natDegree_le (natDegree_pathPoly b w n).1).trans_lt (by exact_mod_cast Nat.lt_succ_self n)

theorem degree_pathTail (b w : ℕ → ℝ) : ∀ n, (pathTail b w n).degree < n ∧ (pathTail b w (n + 1)).degree < (n + 1 : ℕ)
  | 0 => ⟨by simp [pathTail], by simp [pathTail]⟩
  | n + 1 => ⟨(degree_pathTail b w n).2, by
      rw [pathTail]
      refine (degree_sub_le _ _).trans_lt (max_lt ?_ ((deg_C_mul_le _ _).trans_lt ((degree_pathTail b w n).1.trans (by exact_mod_cast (by omega : n < n + 1 + 1)))))
      rw [degree_mul, degree_X_sub_C, add_comm]
      have := (degree_pathTail b w n).2
      rw [show ((n + 1 + 1 : ℕ) : WithBot ℕ) = ((n + 1 : ℕ) : WithBot ℕ) + 1 by push_cast; rfl]
      exact WithBot.add_lt_add_right (by decide) this⟩

/-- The determinant of the path. -/
theorem path_det (b w : ℕ → ℝ) : ∀ n, pathInit b w (n + 1) * pathTail b w (n + 1) - pathPoly b w (n + 1) * pathTail b w n = C (∏ j ∈ range n, w (j + 1))
  | 0 => by simp [pathInit, pathPoly, pathTail]
  | n + 1 => by
    have h1 := path_det b w n
    rw [prod_range_succ, C_mul, ← h1]
    simp only [pathInit, pathPoly, pathTail]
    ring

/-- The characteristic polynomial of a path with positive squared weights. -/
theorem path_forward (b w : ℕ → ℝ) : ∀ n, (∀ j < n, 1 ≤ j → 0 < w j) → ∃ S : Finset ℝ, #S = n ∧ pathPoly b w n = nod S ∧
    ∀ l ∈ S, 0 < (pathInit b w n).eval l * (derivative (nod S)).eval l
  | 0, _ => ⟨∅, rfl, by simp [pathPoly, nod], by simp⟩
  | n + 1, hw => by
    obtain ⟨S, hS, h1, h2⟩ := path_forward b w n fun j hj => hw j (by omega)
    have h3 : pathPoly b w (n + 1) = (C 1 * X - C (b n)) * nod S - C (w n) * pathInit b w n := by rw [pathPoly_succ, h1, C_1, one_mul]
    have hdeg : (C (w n) * pathInit b w n).degree < #S := (deg_C_mul_le _ _).trans_lt (hS ▸ degree_pathInit b w n)
    have hmon : (pathPoly b w (n + 1)).Monic ∧ (pathPoly b w (n + 1)).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
      have h4 : ((X - C (b n)) * nod S).Monic := (monic_X_sub_C _).mul Lagrange.nodal_monic
      have h5 : ((X - C (b n)) * nod S).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
        rw [degree_mul, degree_X_sub_C, Lagrange.degree_nodal, hS]; push_cast; exact add_comm _ _
      have h6 : (C (w n) * pathInit b w n).degree < ((X - C (b n)) * nod S).degree := by
        rw [h5]; exact hdeg.trans (by rw [hS]; exact_mod_cast Nat.lt_succ_self n)
      rw [h3, C_1, one_mul]
      exact ⟨h4.sub_of_left h6, by rw [degree_sub_eq_left_of_degree_lt h6, h5]⟩
    have hF := hmon.1.ne_zero
    rw [h3] at hF
    obtain ⟨T, h4, h5⟩ := interlace hdeg (fun l hl => by
      have hn : 1 ≤ n := by rw [← hS]; exact card_pos.2 ⟨l, hl⟩
      rw [eval_mul, eval_C, mul_assoc]; exact mul_pos (hw n (Nat.lt_succ_self n) hn) (h2 l hl)) zero_le_one hF
    rw [← h3, hmon.1.leadingCoeff, C_1, one_mul] at h4
    refine ⟨T, ?_, h4, fun l hl => ?_⟩
    · have := hmon.2
      rw [h4, Lagrange.degree_nodal] at this
      exact_mod_cast this
    · have h6 := h5 l hl
      rw [← h3, h4, ← h1, mul_comm] at h6
      exact h6

/-- **The inverse problem for a path.** -/
theorem path_inverse : ∀ (n : ℕ) (S : Finset ℝ) (Q : ℝ[X]), #S = n → Q.degree < n → (∀ l ∈ S, 0 < Q.eval l * (derivative (nod S)).eval l) →
    ∃ b w : ℕ → ℝ, (∀ j ≤ n, 1 ≤ j → 0 < w j) ∧ pathPoly b w n = nod S ∧ C (w n) * pathInit b w n = Q
  | 0, S, Q, hS, hQ, _ => ⟨0, 0, fun j h1 h2 => by omega, by rw [card_eq_zero.1 hS]; simp [pathPoly, nod], by
      have : Q = 0 := degree_eq_bot.1 (by simpa using hQ)
      rw [this]; simp [pathInit]⟩
  | n + 1, S, Q, hS, hQ, hs => by
    rw [← hS] at hQ
    have hSn : S.Nonempty := card_pos.1 (by omega)
    -- the leading coefficient is positive
    have hc : 0 < Q.coeff n := by
      rw [partial_fractions hQ, finsetSum_coeff]
      refine sum_pos (fun l hl => ?_) hSn
      have h1 : (nod (S.erase l)).coeff n = 1 := by
        have h2 : (nod (S.erase l)).natDegree = n := by rw [Lagrange.natDegree_nodal, card_erase_of_mem hl, hS]; rfl
        have h3 : (nod (S.erase l)).leadingCoeff = 1 := Lagrange.nodal_monic
        rwa [leadingCoeff, h2] at h3
      rw [coeff_C_mul, h1, mul_one]
      have h4 := hs l hl
      have h5 : (derivative (nod S)).eval l ≠ 0 := fun h => by rw [h, mul_zero] at h4; exact lt_irrefl _ h4
      have h6 : Q.eval l / (derivative (nod S)).eval l = Q.eval l * (derivative (nod S)).eval l / (derivative (nod S)).eval l ^ 2 := by field_simp
      rw [h6]; positivity
    have hQn : Q.natDegree = n := by
      refine le_antisymm ?_ (le_natDegree_of_ne_zero hc.ne')
      have h1 : Q ≠ 0 := fun h => by rw [h, coeff_zero] at hc; exact lt_irrefl _ hc
      have h2 := (natDegree_lt_iff_degree_lt h1).2 hQ
      omega
    have hQ0 : (C 0 * X - C 0) * nod S - Q ≠ 0 := by
      rw [C_0, zero_mul, sub_zero, zero_mul, zero_sub, neg_ne_zero]
      exact fun h => by rw [h, coeff_zero] at hc; exact lt_irrefl _ hc
    obtain ⟨T, h1, h2⟩ := interlace hQ hs le_rfl hQ0
    rw [C_0, zero_mul, sub_zero, zero_mul, zero_sub, leadingCoeff_neg, leadingCoeff, hQn, C_neg, neg_mul, neg_inj] at h1
    simp only [C_0, zero_mul, sub_zero, zero_sub] at h2
    set s := Q.coeff n with hsdef
    have hT : #T = n := by
      have := hQn
      rwa [h1, natDegree_C_mul hc.ne', Lagrange.natDegree_nodal] at this
    have h3 : ∀ m ∈ T, (derivative (nod T)).eval m * (nod S).eval m < 0 := fun m hm => by
      have h4 := h2 m hm
      rw [h1, derivative_neg, derivative_C_mul, eval_neg, eval_mul, eval_C] at h4
      by_contra h5
      push Not at h5
      nlinarith [mul_nonneg hc.le h5]
    obtain ⟨β, hβ⟩ := exists_shift (A := nod T) (L := nod S) Lagrange.nodal_monic Lagrange.nodal_monic (N := n) (by rw [Lagrange.natDegree_nodal, hT])
      (by rw [Lagrange.natDegree_nodal, hS])
    obtain ⟨b, w, h4, h5, h6⟩ := path_inverse n T _ hT hβ fun m hm => by
      have h7 : (nod T).eval m = 0 := eval_nod_mem hm
      rw [eval_sub, eval_mul, h7, mul_zero, zero_sub]
      linarith [h3 m hm]
    refine ⟨Function.update b n β, Function.update w (n + 1) s, fun j hj hj1 => ?_, ?_, ?_⟩
    · by_cases h : j = n + 1
      · rw [h, Function.update_self]; exact hc
      · rw [Function.update_of_ne h]; exact h4 j (by omega) hj1
    · have h7 : pathPoly (Function.update b n β) (Function.update w (n + 1) s) n = pathPoly b w n :=
        pathPoly_congr (fun j hj => Function.update_of_ne (by omega) _ _) fun j hj _ => Function.update_of_ne (by omega) _ _
      have h8 : pathInit (Function.update b n β) (Function.update w (n + 1) s) n = pathInit b w n :=
        pathInit_congr (fun j hj => Function.update_of_ne (by omega) _ _) fun j hj _ => Function.update_of_ne (by omega) _ _
      rw [pathPoly_succ, h7, h8, Function.update_self, Function.update_of_ne (by omega), h6, h5]; ring
    · have h7 : pathPoly (Function.update b n β) (Function.update w (n + 1) s) n = pathPoly b w n :=
        pathPoly_congr (fun j hj => Function.update_of_ne (by omega) _ _) fun j hj _ => Function.update_of_ne (by omega) _ _
      rw [Function.update_self, pathInit, h7, h5, ← h1]

end path

end IsoDos
