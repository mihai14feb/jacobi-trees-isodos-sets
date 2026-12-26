import IsoDos.ThetaUnique
import IsoDos.LogDeriv
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Theta graphs

The graph `theta n` has two hubs that are joined by arms; the arm `i` has `n i` interior vertices. The moments of the density of states only
depend on the arms, up to a trade between the two hubs.
-/

open Finset PowerSeries

namespace IsoDos

local notation "𝓢" => PowerSeries ℝ

namespace Multigraph

section unit

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Multigraph V E)

omit [Fintype V] in
/-- The solution of the equations of the Green's functions in the normalization `g v = X * u v`. -/
theorem exists_unit_solution (b : V → ℝ) (a : E → ℝ) : ∃ (u : V → 𝓢) (f : E → 𝓢),
    (∀ v, constantCoeff (u v) = 1) ∧ (∀ e, constantCoeff (f e) = 0) ∧
    (∀ v, u v * (1 - X * C (b v)) = 1 + ∑ e, ((if G.fst e = v then f e else 0) + if G.snd e = v then f e else 0)) ∧
    (∀ e, f e * (1 + f e) = C (a e ^ 2) * (X * u (G.fst e)) * (X * u (G.snd e))) ∧
    ∀ v k, coeff k (u v) = G.walkMoment v b (fun γ => a γ.1) k := by
  obtain ⟨g, f, hg, hf, h1, h2, h3⟩ := G.exists_solution b fun e => a e ^ 2
  have hX : ∀ v, X ∣ g v := fun v => X_dvd_iff.2 (by rw [← coeff_zero_eq_constantCoeff_apply]; exact hg v)
  choose u hu using hX
  have hf' : ∀ e, constantCoeff (f e) = 0 := fun e => by rw [← coeff_zero_eq_constantCoeff_apply]; exact hf e
  have h4 : ∀ v, u v * (1 - X * C (b v)) = 1 + ∑ e, ((if G.fst e = v then f e else 0) + if G.snd e = v then f e else 0) := fun v =>
    X_mul_cancel (by rw [← h1 v, hu v]; ring)
  refine ⟨u, f, fun v => ?_, hf', h4, fun e => by rw [h2, hu, hu], fun v k => ?_⟩
  · have := congrArg constantCoeff (h4 v)
    simpa [map_sum, apply_ite constantCoeff, hf'] using this
  · rw [← h3 (fun γ => a γ.1) (fun γ => by rw [rev_fst, sq]) v k, hu v, coeff_succ_X_mul]

end unit

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ)

/-- The vertex number `j` on the arm `i`. The hubs are number `0` and number `n i + 1`. -/
def thetaPos (i : ι) (j : ℕ) : Bool ⊕ (Σ i, Fin (n i)) :=
  if j = 0 then .inl false else if h : j - 1 < n i then .inr ⟨i, ⟨j - 1, h⟩⟩ else .inl true

/-- Two hubs, joined by arms; the arm `i` has `n i` interior vertices and the edge `j` of the arm joins the vertices number `j` and `j + 1`. -/
def theta : Multigraph (Bool ⊕ (Σ i, Fin (n i))) (Σ i, Fin (n i + 1)) where
  fst e := thetaPos n e.1 e.2
  snd e := thetaPos n e.1 (e.2 + 1)

omit [Fintype ι] [DecidableEq ι]

theorem thetaPos_zero (i : ι) : thetaPos n i 0 = .inl false := by simp [thetaPos]
theorem thetaPos_succ {i : ι} {j : ℕ} (h : j < n i) : thetaPos n i (j + 1) = .inr ⟨i, ⟨j, h⟩⟩ := by simp [thetaPos, h]
theorem thetaPos_last (i : ι) : thetaPos n i (n i + 1) = .inl true := by simp [thetaPos]

theorem thetaPos_eq_left {i : ι} {j : ℕ} : thetaPos n i j = .inl false ↔ j = 0 := by
  unfold thetaPos; split_ifs <;> simp_all

theorem thetaPos_eq_right {i : ι} {j : ℕ} : thetaPos n i j = .inl true ↔ n i < j := by
  unfold thetaPos
  split_ifs with h1 h2
  · simp [h1]
  · simp; omega
  · simp; omega

theorem thetaPos_eq_inr {i i' : ι} {j j' : ℕ} (h : j < n i) : thetaPos n i' j' = .inr ⟨i, ⟨j, h⟩⟩ ↔ i' = i ∧ j' = j + 1 := by
  constructor
  · unfold thetaPos
    split_ifs with h1 h2
    · simp
    · intro h3
      simp only [Sum.inr.injEq, Sigma.mk.injEq] at h3
      obtain ⟨rfl, h4⟩ := h3
      have := congrArg Fin.val (eq_of_heq h4)
      simp only at this
      exact ⟨rfl, by omega⟩
    · simp
  · rintro ⟨rfl, rfl⟩; exact thetaPos_succ n h

/-- The function `f` on the edges, extended by zero. -/
def armExt {S : Type*} [Zero S] (f : (Σ i, Fin (n i + 1)) → S) (i : ι) (j : ℕ) : S := if h : j < n i + 1 then f ⟨i, ⟨j, h⟩⟩ else 0

theorem armExt_of_lt {S : Type*} [Zero S] (f : (Σ i, Fin (n i + 1)) → S) {i : ι} {j : ℕ} (h : j < n i + 1) : armExt n f i j = f ⟨i, ⟨j, h⟩⟩ :=
  dite_eq_left h

variable [Fintype ι] [DecidableEq ι]

theorem theta_star (f : (Σ i, Fin (n i + 1)) → 𝓢) (v : Bool ⊕ (Σ i, Fin (n i))) :
    ∑ e, ((if (theta n).fst e = v then f e else 0) + if (theta n).snd e = v then f e else 0) =
    ∑ i, ∑ j ∈ range (n i + 1), ((if thetaPos n i j = v then armExt n f i j else 0) + if thetaPos n i (j + 1) = v then armExt n f i j else 0) := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j => (if thetaPos n i j = v then armExt n f i j else 0) + if thetaPos n i (j + 1) = v then armExt n f i j else 0)]
  refine sum_congr rfl fun j _ => ?_
  rw [armExt_of_lt n f j.2]; rfl

theorem theta_star_left (f : (Σ i, Fin (n i + 1)) → 𝓢) :
    ∑ e, ((if (theta n).fst e = .inl false then f e else 0) + if (theta n).snd e = .inl false then f e else 0) = ∑ i, armExt n f i 0 := by
  rw [theta_star]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single 0]
  · simp [thetaPos_eq_left]
  · intro j _ hj; simp [thetaPos_eq_left, hj]
  · intro h; simp at h

theorem theta_star_right (f : (Σ i, Fin (n i + 1)) → 𝓢) :
    ∑ e, ((if (theta n).fst e = .inl true then f e else 0) + if (theta n).snd e = .inl true then f e else 0) = ∑ i, armExt n f i (n i) := by
  rw [theta_star]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (n i)]
  · simp [thetaPos_eq_right]
  · intro j hj hj'
    have := mem_range.1 hj
    simp only [thetaPos_eq_right]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  · intro h; simp at h

theorem theta_star_mid (f : (Σ i, Fin (n i + 1)) → 𝓢) {i : ι} {j : ℕ} (h : j < n i) :
    ∑ e, ((if (theta n).fst e = thetaPos n i (j + 1) then f e else 0) + if (theta n).snd e = thetaPos n i (j + 1) then f e else 0) =
      armExt n f i j + armExt n f i (j + 1) := by
  rw [theta_star, thetaPos_succ n h, Finset.sum_eq_single i]
  · simp only [thetaPos_eq_inr n h, true_and, sum_add_distrib, sum_ite_eq', add_left_inj, mem_range]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), add_comm]
  · intro i' _ hi
    refine sum_eq_zero fun j' _ => ?_
    simp [thetaPos_eq_inr n h, hi]
  · exact fun h => absurd (mem_univ _) h

theorem theta_prod_edge (φ : (Σ i, Fin (n i + 1)) → 𝓢) : ∏ e, (1 + φ e) = ∏ i, ∏ j ∈ range (n i + 1), (1 + armExt n φ i j) := by
  rw [Fintype.prod_sigma]
  refine prod_congr rfl fun i _ => ?_
  rw [← Fin.prod_univ_eq_prod_range (fun j => 1 + armExt n φ i j)]
  exact prod_congr rfl fun j _ => by rw [armExt_of_lt n φ j.2]

omit [DecidableEq ι] in
theorem theta_prod_vertex (u : Bool ⊕ (Σ i, Fin (n i)) → 𝓢) :
    ∏ v, u v = u (.inl false) * u (.inl true) * ∏ i, ∏ j ∈ range (n i), u (thetaPos n i (j + 1)) := by
  rw [Fintype.prod_sum_type, Fintype.prod_bool, Fintype.prod_sigma, mul_comm (u (.inl true))]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [← Fin.prod_univ_eq_prod_range (fun j => u (thetaPos n i (j + 1)))]
  exact prod_congr rfl fun j _ => by rw [thetaPos_succ n j.2]

variable (b : Bool ⊕ (Σ i, Fin (n i)) → ℝ) (a : (Σ i, Fin (n i + 1)) → ℝ)

/-- The potential on the arm `i`. -/
def armPot (i : ι) (j : ℕ) : ℝ := b (thetaPos n i (j + 1))

/-- The squares of the weights on the arm `i`. -/
def armWt (i : ι) (j : ℕ) : ℝ := armExt n (fun e => a e ^ 2) i j

/-- The reduced diagonal entry at the left hub, times the product of all `armP`. -/
noncomputable def hubL : 𝓢 := (1 - X * C (b (.inl false))) * ∏ i, armP (armPot n b i) (armWt n a i) (n i) -
  ∑ i, C (armWt n a i 0) * X ^ 2 * armQ (armPot n b i) (armWt n a i) (n i) * ∏ j ∈ univ.erase i, armP (armPot n b j) (armWt n a j) (n j)

/-- The reduced diagonal entry at the right hub, times the product of all `armP`. -/
noncomputable def hubR : 𝓢 := (1 - X * C (b (.inl true))) * ∏ i, armP (armPot n b i) (armWt n a i) (n i) -
  ∑ i, C (armWt n a i (n i)) * X ^ 2 * armR (armPot n b i) (armWt n a i) (n i) * ∏ j ∈ univ.erase i, armP (armPot n b j) (armWt n a j) (n j)

omit [Fintype ι] in
theorem hub_aux (s : Finset ι) {p y h : ι → 𝓢} {c x : 𝓢} {F : ι → 𝓢} (h1 : x * c = 1 + ∑ i ∈ s, F i) (h2 : ∀ i ∈ s, F i * p i = y i * x + h i * p i) :
    x * (c * ∏ i ∈ s, p i - ∑ i ∈ s, y i * ∏ j ∈ s.erase i, p j) = (1 + ∑ i ∈ s, h i) * ∏ i ∈ s, p i := by
  have h3 : (∑ i ∈ s, F i) * ∏ i ∈ s, p i = ∑ i ∈ s, y i * x * ∏ j ∈ s.erase i, p j + (∑ i ∈ s, h i) * ∏ i ∈ s, p i := by
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_prod_erase s p hi]
    linear_combination (∏ j ∈ s.erase i, p j) * h2 i hi
  have h4 : ∑ i ∈ s, y i * x * ∏ j ∈ s.erase i, p j = x * ∑ i ∈ s, y i * ∏ j ∈ s.erase i, p j := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  linear_combination (∏ i ∈ s, p i) * h1 + h3 + h4

/-- The reduced equations of a theta graph and the trace of the Green's function. -/
theorem theta_reduce : ∃ (P : 𝓢) (h : ι → 𝓢), constantCoeff P ≠ 0 ∧ (∀ i, constantCoeff (h i) = 0) ∧
    P * (hubL n b a * hubR n b a) = (1 + ∑ i, h i) ^ 2 * (∏ i, armP (armPot n b i) (armWt n a i) (n i)) ^ 2 ∧
    (∀ i, h i * (1 + h i) * armP (armPot n b i) (armWt n a i) (n i) ^ 2 =
      X * (C (∏ j ∈ range (n i + 1), armWt n a i j) * X ^ (2 * n i + 1)) * P) ∧
    ∀ k, ∑ v, (theta n).walkMoment v b (fun γ => a γ.1) k =
      coeff k ((Fintype.card (Bool ⊕ (Σ i, Fin (n i))) : 𝓢) + ld P - ld (∏ i, ((1 + h i) * armP (armPot n b i) (armWt n a i) (n i)))) := by
  obtain ⟨u, f, hu, hf, h1, h2, h3⟩ := (theta n).exists_unit_solution b a
  have harm := fun i => integrate_arm (armPot n b i) (armWt n a i) (u := fun j => u (thetaPos n i j)) (f := armExt n f i) (n i)
    (fun j hj => by rw [armExt_of_lt n f (Nat.lt_succ_of_le hj)]; exact hf _)
    (fun j hj => by rw [add_assoc, ← theta_star_mid n f hj]; exact h1 _)
    (fun j hj => by rw [armExt_of_lt n f (Nat.lt_succ_of_le hj), armWt, armExt_of_lt n _ (Nat.lt_succ_of_le hj)]; exact h2 _)
  choose h hh0 hi hii hiii hiv using harm
  simp only [thetaPos_zero, thetaPos_last] at hi hii hiii
  have h4 := h1 (.inl false)
  have h5 := h1 (.inl true)
  rw [theta_star_left] at h4
  rw [theta_star_right] at h5
  have h6 := hub_aux univ h4 fun i _ => hi i
  have h7 := hub_aux univ h5 fun i _ => hii i
  have hP : constantCoeff (u (.inl false) * u (.inl true)) ≠ 0 := by rw [map_mul, hu, hu]; norm_num
  have hM : constantCoeff (∏ i, ∏ j ∈ range (n i), u (thetaPos n i (j + 1))) ≠ 0 := by simp [map_prod, hu]
  have hA : constantCoeff (∏ i, ((1 + h i) * armP (armPot n b i) (armWt n a i) (n i))) ≠ 0 := by simp [map_prod, hh0, constantCoeff_armP]
  refine ⟨u (.inl false) * u (.inl true), h, hP, hh0, ?_, fun i => ?_, fun k => ?_⟩
  · change u (.inl false) * hubL n b a = _ at h6
    change u (.inl true) * hubR n b a = _ at h7
    linear_combination (u (.inl true) * hubR n b a) * h6 + ((1 + ∑ i, h i) * ∏ i, armP (armPot n b i) (armWt n a i) (n i)) * h7
  · rw [hiii i]; ring
  · rw [← sum_congr rfl fun v _ => h3 v k, ← map_sum]
    congr 1
    rw [(theta n).trace_formula hu hf h1 h2, theta_prod_edge, theta_prod_vertex, prod_congr rfl fun i _ => hiv i, prod_mul_distrib, ld_mul hP hM, ld_mul hA hM]
    ring

/-- **Partners on theta graphs**, in terms of power series. -/
theorem theta_moments {b b' : Bool ⊕ (Σ i, Fin (n i)) → ℝ} {a a' : (Σ i, Fin (n i + 1)) → ℝ}
    (h1 : ∀ i, armP (armPot n b' i) (armWt n a' i) (n i) = armP (armPot n b i) (armWt n a i) (n i))
    (h2 : ∀ i, ∏ j ∈ range (n i + 1), armWt n a' i j = ∏ j ∈ range (n i + 1), armWt n a i j)
    (h3 : hubL n b' a' * hubR n b' a' = hubL n b a * hubR n b a) (k : ℕ) :
    ∑ v, (theta n).walkMoment v b' (fun γ => a' γ.1) k = ∑ v, (theta n).walkMoment v b (fun γ => a γ.1) k := by
  obtain ⟨P, h, hP, hh, h4, h5, h6⟩ := theta_reduce n b a
  obtain ⟨P', h', hP', hh', h4', h5', h6'⟩ := theta_reduce n b' a'
  simp only [h1, h2, h3] at h4' h5' h6'
  set p := ∏ i, armP (armPot n b i) (armWt n a i) (n i) with hp
  have hp0 : constantCoeff p = 1 := by simp [hp, map_prod, constantCoeff_armP]
  have hp1 : p * p⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [hp0]; exact one_ne_zero)
  have hD : constantCoeff (hubL n b a * hubR n b a * p⁻¹ ^ 2) ≠ 0 := fun h0 => by
    have h7 := congrArg constantCoeff h4
    have h8 : constantCoeff (hubL n b a * hubR n b a) = 0 := by
      rw [map_mul, map_pow, constantCoeff_inv, hp0] at h0; simpa using h0
    rw [map_mul, h8, mul_zero, map_mul, map_pow, map_pow, hp0] at h7
    simp [map_sum, hh] at h7
  have key := reduced_unique (P := P) (P' := P') (h := h) (h' := h') (p := fun i => armP (armPot n b i) (armWt n a i) (n i) ^ 2) hD
    (fun i => by rw [map_pow, constantCoeff_armP]; norm_num) hh hh'
    (by linear_combination p⁻¹ ^ 2 * h4 + (1 + ∑ i, h i) ^ 2 * (p * p⁻¹ + 1) * hp1)
    (by linear_combination p⁻¹ ^ 2 * h4' + (1 + ∑ i, h' i) ^ 2 * (p * p⁻¹ + 1) * hp1) h5 h5'
  have h9 : h = h' := funext key.1
  rw [h6, h6', key.2, h9]

end Multigraph

end IsoDos
