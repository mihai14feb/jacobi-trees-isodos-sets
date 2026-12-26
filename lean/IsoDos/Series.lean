import IsoDos.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Walks on the universal cover and the Green's functions of the tree

A vertex of the universal cover with base vertex `v₀` is a nonbacktracking walk from `v₀`, stored as the list of its darts, the last dart first.
-/

open Finset

namespace IsoDos

/-- A system of equations in which the value at `i` depends only on the values at lower levels has a solution. -/
theorem exists_fixed {ι α : Type*} [Nonempty α] (d : ι → ℕ) (F : (ι → α) → ι → α)
    (h : ∀ v v' i, (∀ j, d j < d i → v j = v' j) → F v i = F v' i) : ∃ v, ∀ i, v i = F v i := by
  obtain ⟨o⟩ := ‹Nonempty α›
  set a : ℕ → ι → α := fun n => F^[n] fun _ => o with ha
  have key : ∀ k n i, d i = k → k < n → a n i = a (k + 1) i := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro n i hi hn
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      simp only [ha, Function.iterate_succ_apply']
      refine h _ _ _ fun j hj => ?_
      exact (ih (d j) (by omega) n j rfl (by omega)).trans (ih (d j) (by omega) k j rfl (by omega)).symm
  refine ⟨fun i => a (d i + 1) i, fun i => ?_⟩
  change a (d i + 1) i = _
  simp only [ha, Function.iterate_succ_apply']
  refine h _ _ _ fun j hj => ?_
  have := key (d j) (d i) j rfl hj
  simpa only [ha, Function.iterate_succ_apply'] using this

namespace Multigraph

variable {V E : Type*} (G : Multigraph V E)

/-- The vertex where a walk from `v₀` ends. -/
def endpt (v₀ : V) : List (E × Bool) → V
  | [] => v₀
  | γ :: _ => G.tgt γ

/-- `x` is a nonbacktracking walk from `v₀`; the last dart is the head of the list. -/
def IsWalk (v₀ : V) : List (E × Bool) → Prop
  | [] => True
  | γ :: x => IsWalk v₀ x ∧ G.src γ = G.endpt v₀ x ∧ x.head? ≠ some (rev γ)

variable [DecidableEq E]

/-- Walk along the dart `γ` on the universal cover. -/
def stepList (γ : E × Bool) (x : List (E × Bool)) : List (E × Bool) := if x.head? = some (rev γ) then x.tail else γ :: x

variable {G}

theorem stepList_rev (γ : E × Bool) (x : List (E × Bool)) : stepList (rev γ) (γ :: x) = x := by simp [stepList]

theorem stepList_ne {γ : E × Bool} {x : List (E × Bool)} (h : x.head? ≠ some (rev γ)) : stepList γ x = γ :: x := ite_eq_right h

theorem isWalk_stepList {v₀ : V} {γ : E × Bool} {x : List (E × Bool)} (hx : G.IsWalk v₀ x) (hγ : G.src γ = G.endpt v₀ x) :
    G.IsWalk v₀ (stepList γ x) := by
  by_cases h : x.head? = some (rev γ)
  · obtain ⟨y, rfl⟩ : ∃ y, x = rev γ :: y := by cases x <;> simp_all
    have : stepList γ (rev γ :: y) = y := by simp [stepList]
    rw [this]; exact hx.1
  · rw [stepList_ne h]; exact ⟨hx, hγ, h⟩

variable (G) [DecidableEq V] [Fintype E] {S : Type*} [CommRing S]

/-- The periodic Jacobi operator on the universal cover, acting on functions. -/
def act (v₀ : V) (b : V → S) (c : E × Bool → S) (ψ : List (E × Bool) → S) (x : List (E × Bool)) : S :=
  b (G.endpt v₀ x) * ψ x + ∑ γ with G.src γ = G.endpt v₀ x, c γ * ψ (stepList γ x)

/-- The delta function at the base point. -/
def delta : List (E × Bool) → S
  | [] => 1
  | _ :: _ => 0

/-- The diagonal entry at the base point `v₀` of the `k`-th power of the Jacobi operator. -/
def walkMoment (v₀ : V) (b : V → S) (c : E × Bool → S) (k : ℕ) : S := (G.act v₀ b c)^[k] delta []

variable {G}

theorem act_nil (v₀ : V) (b : V → S) (c : E × Bool → S) (ψ : List (E × Bool) → S) :
    G.act v₀ b c ψ [] = b v₀ * ψ [] + ∑ γ with G.src γ = v₀, c γ * ψ (stepList γ []) := rfl

theorem act_cons (v₀ : V) (b : V → S) (c : E × Bool → S) (ψ : List (E × Bool) → S) (γ : E × Bool) (x : List (E × Bool)) :
    G.act v₀ b c ψ (γ :: x) = b (G.tgt γ) * ψ (γ :: x) + ∑ γ' with G.src γ' = G.tgt γ, c γ' * ψ (stepList γ' (γ :: x)) := rfl

theorem act_congr {v₀ : V} {b : V → S} {c : E × Bool → S} {ψ ψ' : List (E × Bool) → S} (h : ∀ x, G.IsWalk v₀ x → ψ x = ψ' x)
    {x : List (E × Bool)} (hx : G.IsWalk v₀ x) : G.act v₀ b c ψ x = G.act v₀ b c ψ' x := by
  unfold act
  rw [h x hx]
  congr 1
  refine sum_congr rfl fun γ hγ => ?_
  rw [h _ (isWalk_stepList hx (mem_filter.1 hγ).2)]

theorem map_act {S' : Type*} [CommRing S'] (φ : S →+* S') (v₀ : V) (b : V → S) (c : E × Bool → S) (ψ : List (E × Bool) → S)
    (x : List (E × Bool)) : φ (G.act v₀ b c ψ x) = G.act v₀ (fun v => φ (b v)) (fun γ => φ (c γ)) (fun y => φ (ψ y)) x := by
  simp [act, map_sum]

theorem map_walkMoment {S' : Type*} [CommRing S'] (φ : S →+* S') (v₀ : V) (b : V → S) (c : E × Bool → S) (k : ℕ) :
    φ (G.walkMoment v₀ b c k) = G.walkMoment v₀ (fun v => φ (b v)) (fun γ => φ (c γ)) k := by
  have key : ∀ k x, φ ((G.act v₀ b c)^[k] delta x) = (G.act v₀ (fun v => φ (b v)) fun γ => φ (c γ))^[k] delta x := by
    intro k
    induction k with
    | zero => intro x; cases x <;> simp [delta]
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_act]
      congr 1
      funext y; exact ih y
  exact key k []

/-! ### The Green's functions -/

open PowerSeries

variable (G) in
/-- The base vertex of an index. -/
def base : V ⊕ E × Bool → V := Sum.elim id G.tgt

variable (G) in
/-- The darts that lead away. -/
def out : V ⊕ E × Bool → Finset (E × Bool)
  | .inl v => univ.filter fun γ => G.src γ = v
  | .inr γ => univ.filter fun γ' => G.src γ' = G.tgt γ ∧ γ' ≠ rev γ

theorem coeff_mul_congr {f f' g g' : S⟦X⟧} {n : ℕ} (h : ∀ k ≤ n, coeff k f = coeff k f') (h' : ∀ k ≤ n, coeff k g = coeff k g') :
    coeff n (f * g) = coeff n (f' * g') := by
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun p hp => ?_
  have := mem_antidiagonal.1 hp
  rw [h _ (by omega), h' _ (by omega)]

variable (G) in
theorem exists_green (b : V → S) (w : E → S) : ∃ m : V ⊕ E × Bool → S⟦X⟧, ∀ i,
    m i = X + X * (m i * (C (b (G.base i)) + ∑ γ ∈ G.out i, C (w γ.1) * m (.inr γ))) := by
  classical
  obtain ⟨v, hv⟩ := exists_fixed (α := S) (fun p : (V ⊕ E × Bool) × ℕ => p.2)
    (fun v p => coeff p.2 (X + X * (PowerSeries.mk (fun n => v (p.1, n)) *
      (C (b (G.base p.1)) + ∑ γ ∈ G.out p.1, C (w γ.1) * PowerSeries.mk fun n => v (.inr γ, n))) : S⟦X⟧)) (by
      rintro v v' ⟨i, n⟩ h
      dsimp only at h ⊢
      rw [map_add, map_add]
      congr 1
      cases n with
      | zero => simp
      | succ n =>
        rw [coeff_succ_X_mul, coeff_succ_X_mul]
        refine coeff_mul_congr (fun k hk => ?_) fun k hk => ?_
        · rw [coeff_mk, coeff_mk]; exact h (i, k) (Nat.lt_succ_of_le hk)
        · rw [map_add, map_add, map_sum, map_sum]
          congr 1
          refine sum_congr rfl fun γ _ => ?_
          rw [coeff_C_mul, coeff_C_mul, coeff_mk, coeff_mk]
          rw [h (.inr γ, k) (Nat.lt_succ_of_le hk)])
  refine ⟨fun i => PowerSeries.mk fun n => v (i, n), fun i => ?_⟩
  ext n
  rw [coeff_mk]
  exact hv (i, n)

section green

variable {b : V → S} {w : E → S} {m : V ⊕ E × Bool → S⟦X⟧}
  (hm : ∀ i, m i = X + X * (m i * (C (b (G.base i)) + ∑ γ ∈ G.out i, C (w γ.1) * m (.inr γ))))

variable (G) in
/-- The wave function on the cover. -/
noncomputable def wave (m : V ⊕ E × Bool → S⟦X⟧) (c : E × Bool → S) (v₀ : V) : List (E × Bool) → S⟦X⟧
  | [] => m (.inl v₀)
  | γ :: x => C (c (rev γ)) * m (.inr γ) * wave m c v₀ x

include hm

theorem wave_eq {c : E × Bool → S} (hc : ∀ γ, c γ * c (rev γ) = w γ.1) (v₀ : V) {x : List (E × Bool)} (hx : G.IsWalk v₀ x) :
    wave m c v₀ x = X * C (delta x) + X * G.act v₀ (fun v => C (b v)) (fun γ => C (c γ)) (wave m c v₀) x := by
  cases x with
  | nil =>
    have h1 : ∀ γ : E × Bool, C (c γ) * wave m c v₀ (stepList γ []) = m (.inl v₀) * (C (w γ.1) * m (.inr γ)) := fun γ => by
      rw [stepList_ne (by simp), wave, wave, ← hc γ, map_mul]; ring
    rw [act_nil, sum_congr rfl fun γ _ => h1 γ, ← mul_sum]
    simp only [delta, map_one, mul_one]
    have h2 := hm (.inl v₀)
    simp only [base, out, Sum.elim_inl, id] at h2
    change m (.inl v₀) = X + X * (C (b v₀) * m (.inl v₀) + _)
    linear_combination h2
  | cons γ y =>
    have h0 : rev γ ∈ univ.filter fun γ' : E × Bool => G.src γ' = G.tgt γ := by simp
    have h1 : ∀ γ' ∈ (univ.filter fun γ' : E × Bool => G.src γ' = G.tgt γ).erase (rev γ),
        C (c γ') * wave m c v₀ (stepList γ' (γ :: y)) = wave m c v₀ (γ :: y) * (C (w γ'.1) * m (.inr γ')) := fun γ' h => by
      rw [stepList_ne, wave, ← hc γ', map_mul]
      · ring
      · intro h3
        simp only [List.head?_cons, Option.some.injEq] at h3
        exact (mem_erase.1 h).1 (by rw [h3, rev_rev])
    have h2 : (univ.filter fun γ' : E × Bool => G.src γ' = G.tgt γ).erase (rev γ) = G.out (.inr γ) := by
      ext γ'; simp [out, and_comm]
    simp only [delta, map_zero, mul_zero, zero_add]
    rw [act_cons, ← add_sum_erase _ _ h0, sum_congr rfl h1, ← mul_sum, h2, stepList_rev]
    have h3 := hm (.inr γ)
    simp only [base, Sum.elim_inr] at h3
    simp only [wave]
    linear_combination (C (c (rev γ)) * wave m c v₀ y) * h3

theorem coeff_zero_green (i : V ⊕ E × Bool) : coeff 0 (m i) = 0 := by
  rw [hm i]; simp

theorem coeff_wave {c : E × Bool → S} (hc : ∀ γ, c γ * c (rev γ) = w γ.1) (v₀ : V) (k : ℕ) :
    ∀ x, G.IsWalk v₀ x → coeff (k + 1) (wave m c v₀ x) = (G.act v₀ b c)^[k] delta x := by
  have h1 : ∀ n x, coeff n (G.act v₀ (fun v => C (b v)) (fun γ => C (c γ)) (wave m c v₀) x) =
      G.act v₀ b c (fun y => coeff n (wave m c v₀ y)) x := by
    intro n x
    simp [act, map_sum, coeff_C_mul]
  have h0 : ∀ x, coeff 0 (wave m c v₀ x) = 0 := by
    intro x
    induction x with
    | nil => exact coeff_zero_green hm _
    | cons γ y ih =>
      simp only [coeff_zero_eq_constantCoeff_apply] at ih ⊢
      rw [wave, map_mul, ih, mul_zero]
  induction k with
  | zero =>
    intro x hx
    rw [wave_eq hm hc v₀ hx, map_add, coeff_succ_X_mul, coeff_succ_X_mul, h1]
    simp [act, h0]
  | succ k ih =>
    intro x hx
    rw [wave_eq hm hc v₀ hx, map_add, coeff_succ_X_mul, coeff_succ_X_mul, h1, Function.iterate_succ_apply', coeff_C, ite_eq_right (by omega), zero_add]
    exact act_congr ih hx

theorem coeff_green {c : E × Bool → S} (hc : ∀ γ, c γ * c (rev γ) = w γ.1) (v₀ : V) (k : ℕ) :
    coeff (k + 1) (m (.inl v₀)) = G.walkMoment v₀ b c k := coeff_wave hm hc v₀ k [] trivial

theorem green_src (γ : E × Bool) : m (.inl (G.src γ)) = m (.inr (rev γ)) * (1 + C (w γ.1) * m (.inl (G.src γ)) * m (.inr γ)) := by
  have h1 := hm (.inl (G.src γ))
  have h2 := hm (.inr (rev γ))
  have h0 : γ ∈ G.out (.inl (G.src γ)) := by simp [out]
  have h3 : (G.out (.inl (G.src γ))).erase γ = G.out (.inr (rev γ)) := by ext γ'; simp [out, and_comm]
  rw [← add_sum_erase _ _ h0, h3] at h1
  simp only [base, Sum.elim_inl, Sum.elim_inr, id, tgt_rev] at h1 h2
  refine X_mul_cancel ?_
  set A := ∑ γ' ∈ G.out (.inr (rev γ)), C (w γ'.1) * m (.inr γ')
  linear_combination m (.inr (rev γ)) * h1 - m (.inl (G.src γ)) * h2

theorem green_flow (γ : E × Bool) : C (w γ.1) * m (.inl (G.src γ)) * m (.inr γ) = C (w γ.1) * m (.inl (G.tgt γ)) * m (.inr (rev γ)) := by
  have h1 := green_src hm γ
  have h2 := green_src hm (rev γ)
  rw [rev_rev, src_rev, rev_fst] at h2
  linear_combination (C (w γ.1) * m (.inl (G.tgt γ))) * h1 - (C (w γ.1) * m (.inl (G.src γ))) * h2

end green

omit [DecidableEq E] in
theorem sum_src {M : Type*} [AddCommMonoid M] (v : V) (F : E × Bool → M) : ∑ γ with G.src γ = v, F γ =
    ∑ e, ((if G.fst e = v then F (e, true) else 0) + if G.snd e = v then F (e, false) else 0) := by
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool]; rfl

variable (G) in
/-- **The algebraic equations of the Green's functions.** -/
theorem exists_solution (b : V → S) (w : E → S) : ∃ (g : V → S⟦X⟧) (f : E → S⟦X⟧),
    (∀ v, coeff 0 (g v) = 0) ∧ (∀ e, coeff 0 (f e) = 0) ∧
    (∀ v, g v * (1 - X * C (b v)) = X * (1 + ∑ e, ((if G.fst e = v then f e else 0) + if G.snd e = v then f e else 0))) ∧
    (∀ e, f e * (1 + f e) = C (w e) * g (G.fst e) * g (G.snd e)) ∧
    ∀ c : E × Bool → S, (∀ γ, c γ * c (rev γ) = w γ.1) → ∀ v k, coeff (k + 1) (g v) = G.walkMoment v b c k := by
  obtain ⟨m, hm⟩ := G.exists_green b w
  refine ⟨fun v => m (.inl v), fun e => C (w e) * m (.inl (G.fst e)) * m (.inr (e, true)), fun v => coeff_zero_green hm _, fun e => ?_,
    fun v => ?_, fun e => ?_, fun c hc v k => coeff_green hm hc v k⟩
  · have := coeff_zero_green hm (.inr (e, true))
    simp only [coeff_zero_eq_constantCoeff_apply] at this ⊢
    rw [map_mul, this, mul_zero]
  · have h1 := hm (.inl v)
    simp only [base, out, Sum.elim_inl, id] at h1
    rw [sum_src] at h1
    have h2 : m (.inl v) * ∑ e, ((if G.fst e = v then C (w e) * m (.inr (e, true)) else 0) +
        if G.snd e = v then C (w e) * m (.inr (e, false)) else 0) =
        ∑ e, ((if G.fst e = v then C (w e) * m (.inl (G.fst e)) * m (.inr (e, true)) else 0) +
          if G.snd e = v then C (w e) * m (.inl (G.fst e)) * m (.inr (e, true)) else 0) := by
      rw [mul_sum]
      refine sum_congr rfl fun e _ => ?_
      rw [mul_add]
      congr 1
      · split_ifs with h
        · rw [h]; ring
        · rw [mul_zero]
      · split_ifs with h
        · have h3 := green_flow hm (e, true)
          simp only [src_true, tgt_true, rev, Bool.not_true] at h3
          rw [h3, h]; ring
        · rw [mul_zero]
    linear_combination h1 + X * h2
  · have h1 := green_src hm (e, false)
    have h2 := green_flow hm (e, true)
    simp only [src_true, tgt_true, src_false, rev, Bool.not_true, Bool.not_false] at h1 h2
    linear_combination (-(C (w e) * m (.inl (G.fst e)))) * h1 +
      (C (w e) * m (.inl (G.fst e)) * m (.inr (e, true))) * h2

end Multigraph

end IsoDos
