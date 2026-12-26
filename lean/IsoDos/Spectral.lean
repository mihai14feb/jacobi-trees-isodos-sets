import IsoDos.Series
import IsoDos.Resolvent
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# From eigenvectors without zeros to all matrices

A family of polynomials in the potential and the weights that vanishes at every eigenvector without zero entries vanishes.
-/

open Finset

namespace IsoDos.Multigraph

variable {V E : Type*} {G : Multigraph V E}

theorem Connected.exists_dist (h : G.Connected) (i : V) : ∃ d : V → ℕ, d i = 0 ∧
    (∀ j, j ≠ i → ∃ e j', G.Joins e j j' ∧ d j' + 1 = d j) ∧ ∀ e, d (G.fst e) ≤ d (G.snd e) + 1 ∧ d (G.snd e) ≤ d (G.fst e) + 1 := by
  classical
  obtain ⟨R, hR0, hRs⟩ : ∃ R : ℕ → V → Prop, (∀ j, R 0 j ↔ j = i) ∧ ∀ n j, R (n + 1) j ↔ R n j ∨ ∃ e j', G.Joins e j j' ∧ R n j' :=
    ⟨fun n => Nat.rec (fun j => j = i) (fun _ P j => P j ∨ ∃ e j', G.Joins e j j' ∧ P j') n, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  have hex : ∀ j, ∃ n, R n j := fun j => by
    induction h i j with
    | refl => exact ⟨0, (hR0 _).2 rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨e, he⟩ := hbc
      exact ⟨n + 1, (hRs _ _).2 (Or.inr ⟨e, b, he.symm, hn⟩)⟩
  have hstep : ∀ e j j', G.Joins e j j' → Nat.find (hex j) ≤ Nat.find (hex j') + 1 := fun e j j' he =>
    Nat.find_min' _ ((hRs _ _).2 (Or.inr ⟨e, j', he, Nat.find_spec (hex j')⟩))
  refine ⟨fun j => Nat.find (hex j), (Nat.find_eq_zero _).2 ((hR0 _).2 rfl), fun j hj => ?_, fun e => ⟨hstep e _ _ (Or.inl ⟨rfl, rfl⟩), hstep e _ _ (Or.inr ⟨rfl, rfl⟩)⟩⟩
  obtain ⟨m, hm⟩ : ∃ m, Nat.find (hex j) = m + 1 := ⟨Nat.find (hex j) - 1, by
    have : Nat.find (hex j) ≠ 0 := fun h0 => hj ((hR0 _).1 ((Nat.find_eq_zero _).1 h0))
    omega⟩
  have h1 := Nat.find_spec (hex j)
  rw [hm, hRs] at h1
  obtain ⟨e, j', he, hj'⟩ := h1.resolve_left (Nat.find_min (hex j) (by omega))
  exact ⟨e, j', he, by have h2 := hstep e j j' he; have h3 := Nat.find_min' (hex j') hj'; change Nat.find (hex j') + 1 = Nat.find (hex j); omega⟩

open MvPolynomial

/-- The scaling of the weights by the variable. -/
noncomputable def scal : MvPolynomial (V ⊕ E) ℝ →ₐ[ℝ] Polynomial (MvPolynomial (V ⊕ E) ℝ) :=
  aeval (Sum.elim (fun v => Polynomial.C (X (.inl v))) fun e => Polynomial.X * Polynomial.C (X (.inr e)))

theorem eval₂_scal (β : V → ℝ) (ρ : E → ℝ) (δ : ℝ) (q : MvPolynomial (V ⊕ E) ℝ) :
    (scal q).eval₂ (eval (Sum.elim β ρ)) δ = eval (Sum.elim β fun e => δ * ρ e) q := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    have : scal (C r : MvPolynomial (V ⊕ E) ℝ) = Polynomial.C (C r) := by
      rw [scal, aeval_C]; rfl
    rw [this, Polynomial.eval₂_C, eval_C, eval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p s hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    congr 1
    cases s with
    | inl v => simp [scal]
    | inr e => simp [scal]; ring

variable [DecidableEq V] [Fintype V] [Fintype E]

theorem dense_point (hconn : G.Connected) (c : ℕ → MvPolynomial (V ⊕ E) ℝ)
    (h : ∀ (z : ℝ) (u : V → ℝ) (a : E → ℝ), 0 < z → (∀ v, u v ≠ 0) →
      ∑ k ∈ range (Fintype.card V), z ^ k * eval (Sum.elim (fun v => z - (∑ e, a e * ((if G.fst e = v then u (G.snd e) else 0) +
        if G.snd e = v then u (G.fst e) else 0)) / u v) a) (c k) = 0)
    (n : ℕ) (IH : ∀ l < n, ∀ k < Fintype.card V, (scal (c k)).coeff l = 0) (i : V) (b : V → ℝ) (ρ : E → ℝ) (hbi : 0 < b i)
    (hbj : ∀ j, j ≠ i → b j < 0) (hρ : ∀ e, 0 < ρ e) :
    ∑ k ∈ range (Fintype.card V), b i ^ k * eval (Sum.elim b ρ) ((scal (c k)).coeff n) = 0 := by
  obtain ⟨d, hd0, hd1, hd2⟩ := hconn.exists_dist i
  obtain ⟨v, hv⟩ := exists_fixed (α := ℝ) d (fun v j => if j = i then 1 else
    (∑ e, ρ e * ((if G.fst e = j ∧ d (G.snd e) + 1 = d j then v (G.snd e) else 0) +
      if G.snd e = j ∧ d (G.fst e) + 1 = d j then v (G.fst e) else 0)) / (b i - b j)) (fun v v' j hj => by
    split_ifs with h1
    · rfl
    congr 1
    refine sum_congr rfl fun e _ => ?_
    congr 2
    · split_ifs with h2
      · exact hj _ (by omega)
      · rfl
    · split_ifs with h2
      · exact hj _ (by omega)
      · rfl)
  have hpos : ∀ m j, d j = m → 0 < v j := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
      intro j hj
      rw [hv j]
      split_ifs with h1
      · exact one_pos
      have hnn : ∀ (e : E), 0 ≤ (if G.fst e = j ∧ d (G.snd e) + 1 = d j then v (G.snd e) else 0) := fun e => by
        split_ifs with h2
        · exact (ihm _ (by omega) _ rfl).le
        · exact le_rfl
      have hnn' : ∀ (e : E), 0 ≤ (if G.snd e = j ∧ d (G.fst e) + 1 = d j then v (G.fst e) else 0) := fun e => by
        split_ifs with h2
        · exact (ihm _ (by omega) _ rfl).le
        · exact le_rfl
      obtain ⟨e, j', he, hj'⟩ := hd1 j h1
      refine div_pos (sum_pos' (fun e _ => mul_nonneg (hρ e).le (add_nonneg (hnn e) (hnn' e))) ⟨e, mem_univ _, mul_pos (hρ e) ?_⟩)
        (by have := hbj j h1; linarith)
      have h3 := ihm (d j') (by omega) j' rfl
      rcases he with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · refine add_pos_of_pos_of_nonneg ?_ (hnn' e)
        rw [ite_eq_left ⟨h4, by rw [h5]; exact hj'⟩, h5]; exact h3
      · refine add_pos_of_nonneg_of_pos (hnn e) ?_
        rw [ite_eq_left ⟨h5, by rw [h4]; exact hj'⟩, h4]; exact h3
  have hvpos : ∀ j, 0 < v j := fun j => hpos _ j rfl
  let β : ℝ → V → ℝ := fun δ j => b i - (∑ e, ρ e * ((if G.fst e = j then δ ^ (d (G.snd e) + 1 - d j) * v (G.snd e) else 0) +
    if G.snd e = j then δ ^ (d (G.fst e) + 1 - d j) * v (G.fst e) else 0)) / v j
  have hβ0 : β 0 = b := by
    funext j
    have h1 : (∑ e, ρ e * ((if G.fst e = j then (0 : ℝ) ^ (d (G.snd e) + 1 - d j) * v (G.snd e) else 0) +
        if G.snd e = j then (0 : ℝ) ^ (d (G.fst e) + 1 - d j) * v (G.fst e) else 0)) = v j * (b i - b j) := by
      have h2 : ∀ (p : Prop) [Decidable p] (m : ℕ) (r : ℝ), (p → d j ≤ m + 1) →
          (if p then (0 : ℝ) ^ (m + 1 - d j) * r else 0) = if p ∧ m + 1 = d j then r else 0 := fun p _ m r hp => by
        by_cases h3 : p
        · have := hp h3
          by_cases h4 : m + 1 = d j
          · simp [h3, h4]
          · rw [ite_eq_left h3, ite_eq_right (fun h => h4 h.2), zero_pow (by omega), zero_mul]
        · rw [ite_eq_right h3, ite_eq_right (fun h => h3 h.1)]
      rw [sum_congr rfl fun e _ => by rw [h2 _ _ _ (fun h => h ▸ (hd2 e).1), h2 _ _ _ (fun h => h ▸ (hd2 e).2)]]
      by_cases hj : j = i
      · subst hj
        rw [sub_self, mul_zero]
        refine sum_eq_zero fun e _ => ?_
        rw [hd0, ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega)]; ring
      · have h5 := hv j
        rw [ite_eq_right hj, eq_div_iff (by have := hbj j hj; linarith)] at h5
        exact h5.symm
    simp only [β]
    rw [h1, mul_div_cancel_left₀ _ (hvpos j).ne']; ring
  have hβc : ∀ j, Continuous fun δ => β δ j := fun j => by
    refine continuous_const.sub (Continuous.div_const (continuous_finsetSum _ fun e _ => continuous_const.mul (Continuous.add ?_ ?_)) _)
    · split_ifs <;> fun_prop
    · split_ifs <;> fun_prop
  have hdiv : ∀ k, ∃ τ, k < Fintype.card V → scal (c k) = Polynomial.X ^ n * τ := fun k => by
    by_cases hk : k < Fintype.card V
    · obtain ⟨τ, hτ⟩ := Polynomial.X_pow_dvd_iff.2 fun l hl => IH l hl k hk
      exact ⟨τ, fun _ => hτ⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose τ hτ using hdiv
  let Ξ : ℝ → ℝ := fun δ => ∑ k ∈ range (Fintype.card V), b i ^ k * (τ k).eval₂ (eval (Sum.elim (β δ) ρ)) δ
  have hΞc : Continuous Ξ := by
    refine continuous_finsetSum _ fun k _ => continuous_const.mul ?_
    simp only [Polynomial.eval₂_eq_sum_range]
    refine continuous_finsetSum _ fun l _ => Continuous.mul ?_ (continuous_pow l)
    refine (MvPolynomial.continuous_eval _).comp (continuous_pi fun s => ?_)
    cases s with
    | inl v => exact hβc v
    | inr e => exact continuous_const
  have hΞ0 : ∀ δ, δ ≠ 0 → Ξ δ = 0 := fun δ hδ => by
    have h1 := h (b i) (fun j => δ ^ d j * v j) (fun e => δ * ρ e) hbi fun j => mul_ne_zero (pow_ne_zero _ hδ) (hvpos j).ne'
    have h2 : (fun j => b i - (∑ e, δ * ρ e * ((if G.fst e = j then δ ^ d (G.snd e) * v (G.snd e) else 0) +
        if G.snd e = j then δ ^ d (G.fst e) * v (G.fst e) else 0)) / (δ ^ d j * v j)) = β δ := by
      funext j
      have h3 : ∀ (p : Prop) [Decidable p] (m : ℕ) (r : ℝ), (p → d j ≤ m + 1) →
          δ * (if p then δ ^ m * r else 0) = δ ^ d j * if p then δ ^ (m + 1 - d j) * r else 0 := fun p _ m r hp => by
        by_cases h4 : p
        · rw [ite_eq_left h4, ite_eq_left h4, ← mul_assoc, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (hp h4), pow_succ']
        · rw [ite_eq_right h4, ite_eq_right h4, mul_zero, mul_zero]
      have h5 : (∑ e, δ * ρ e * ((if G.fst e = j then δ ^ d (G.snd e) * v (G.snd e) else 0) +
          if G.snd e = j then δ ^ d (G.fst e) * v (G.fst e) else 0)) =
          δ ^ d j * ∑ e, ρ e * ((if G.fst e = j then δ ^ (d (G.snd e) + 1 - d j) * v (G.snd e) else 0) +
            if G.snd e = j then δ ^ (d (G.fst e) + 1 - d j) * v (G.fst e) else 0) := by
        rw [mul_sum]
        refine sum_congr rfl fun e _ => ?_
        linear_combination ρ e * h3 (G.fst e = j) (d (G.snd e)) (v (G.snd e)) (fun h => h ▸ (hd2 e).1) +
          ρ e * h3 (G.snd e = j) (d (G.fst e)) (v (G.fst e)) (fun h => h ▸ (hd2 e).2)
      simp only [β]
      rw [h5, mul_div_mul_left _ _ (pow_ne_zero _ hδ)]
    rw [h2] at h1
    have h6 : δ ^ n * Ξ δ = 0 := by
      rw [← h1, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [← eval₂_scal, hτ k (mem_range.1 hk), Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
      ring
    exact (mul_eq_zero.1 h6).resolve_left (pow_ne_zero _ hδ)
  have hz : Ξ 0 = 0 := by
    have h1 : Set.EqOn Ξ (fun _ => 0) {(0 : ℝ)}ᶜ := fun δ hδ => hΞ0 δ hδ
    exact congrFun (Continuous.ext_on (dense_compl_singleton 0) hΞc continuous_const h1) 0
  rw [← hz]
  refine sum_congr rfl fun k hk => ?_
  rw [hβ0, Polynomial.eval₂_at_zero, hτ k (mem_range.1 hk)]
  have := Polynomial.coeff_X_pow_mul (τ k) n 0
  rw [zero_add] at this
  rw [this]

/-- Polynomials that vanish at all eigenvectors without zero entries. -/
theorem dense (hconn : G.Connected) (c : ℕ → MvPolynomial (V ⊕ E) ℝ)
    (h : ∀ (z : ℝ) (u : V → ℝ) (a : E → ℝ), 0 < z → (∀ v, u v ≠ 0) →
      ∑ k ∈ range (Fintype.card V), z ^ k * eval (Sum.elim (fun v => z - (∑ e, a e * ((if G.fst e = v then u (G.snd e) else 0) +
        if G.snd e = v then u (G.fst e) else 0)) / u v) a) (c k) = 0) :
    ∀ k < Fintype.card V, c k = 0 := by
  have key : ∀ n, ∀ k < Fintype.card V, (scal (c k)).coeff n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      have h1 : ∀ i : V, ∑ k ∈ range (Fintype.card V), X (.inl i) ^ k * (scal (c k)).coeff n = 0 := fun i => by
        refine funext_set (Sum.elim (fun j => if j = i then Set.Ioi 0 else Set.Iio 0) fun _ => Set.Ioi 0) (fun s => ?_) fun x hx => ?_
        · rcases s with j | e
          · simp only [Sum.elim_inl]; split_ifs
            · exact Set.Ioi_infinite _
            · exact Set.Iio_infinite _
          · exact Set.Ioi_infinite _
        · have h2 := dense_point hconn c h n IH i (fun v => x (.inl v)) (fun e => x (.inr e))
            (by simpa using hx (.inl i) (Set.mem_univ _)) (fun j hj => by simpa [hj] using hx (.inl j) (Set.mem_univ _))
            fun e => by simpa using hx (.inr e) (Set.mem_univ _)
          have h3 : (Sum.elim (fun v => x (.inl v)) fun e => x (.inr e)) = x := by funext s; cases s <;> rfl
          rw [h3] at h2
          simpa [map_sum] using h2
      intro k hk
      let idx := Fintype.equivFin V
      refine funext_set (Sum.elim (fun v => Set.Ioo ((idx v : ℕ) : ℝ) ((idx v : ℕ) + 1)) fun _ => Set.univ) (fun s => ?_) fun x hx => ?_
      · rcases s with j | e
        · exact Set.Ioo_infinite (by linarith)
        · exact Set.infinite_univ
      · have h2 : Function.Injective fun m => x (.inl (idx.symm m)) := fun m m' hmm => by
          have h3 := hx (.inl (idx.symm m)) (Set.mem_univ _)
          have h4 := hx (.inl (idx.symm m')) (Set.mem_univ _)
          simp only [Sum.elim_inl, Equiv.apply_symm_apply, Set.mem_Ioo] at h3 h4 hmm
          rw [hmm] at h3
          have h5 : (m : ℕ) < m' + 1 := by exact_mod_cast h3.1.trans h4.2
          have h6 : (m' : ℕ) < m + 1 := by exact_mod_cast h4.1.trans h3.2
          exact Fin.ext (by omega)
        have h3 := Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (v := fun k : Fin (Fintype.card V) => eval x ((scal (c k)).coeff n)) h2
          fun m => by
            have h4 := congrArg (eval x) (h1 (idx.symm m))
            simp only [map_sum, map_mul, map_pow, eval_X, map_zero] at h4
            rw [← h4, Finset.sum_range]
        simpa using congrFun h3 ⟨k, hk⟩
  intro k hk
  have h1 : scal (c k) = 0 := Polynomial.ext fun n => by rw [key n k hk, Polynomial.coeff_zero]
  refine MvPolynomial.funext fun x => ?_
  have h2 := eval₂_scal (fun v => x (.inl v)) (fun e => x (.inr e)) 1 (c k)
  have h3 : (Sum.elim (fun v => x (.inl v)) fun e => 1 * x (.inr e)) = x := by funext s; cases s <;> simp
  rw [h3, h1, Polynomial.eval₂_zero] at h2
  rw [← h2, map_zero]

end IsoDos.Multigraph
