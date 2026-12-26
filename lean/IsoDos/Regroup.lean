import IsoDos.Inverse

/-!
# Regrouping the zeros on a theta graph

`theta_regroup_iff`: let the characteristic polynomials of the arms of a theta graph have no common zeros. Two monic polynomials `L`, `R` with the same
product as the characteristic polynomials of the graph without one hub come from positive parameters with the same arms and the same products of the
weights if and only if `L` has the sign opposite to the derivative of the product of the arms at the zeros of the arms.

`theta_regroup`: these parameters are in the IsoDOS set.
-/

open Finset Polynomial

namespace IsoDos

/-- The determinant of a path at a zero of the characteristic polynomial. -/
theorem path_root (b w : ℕ → ℝ) {n : ℕ} {l : ℝ} (h : (pathPoly b w n).eval l = 0) :
    w 0 * (pathTail b w n).eval l * (w n * (pathInit b w n).eval l) = ∏ j ∈ range (n + 1), w j := by
  cases n with
  | zero => simp [pathPoly] at h
  | succ n =>
    have h1 := congrArg (eval l) (path_det b w n)
    rw [eval_sub, eval_mul, eval_mul, h, zero_mul, sub_zero, eval_C] at h1
    rw [prod_range_succ, prod_range_succ', ← h1]; ring

namespace Multigraph

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}

section hub

variable {S : ι → Finset ℝ} {p y : ι → ℝ[X]} {r : ι → ℝ} {c : ℝ}

theorem hub_eval {i : ι} {l : ℝ} (h : (p i).eval l = 0) : ((X - C c) * ∏ i, p i - ∑ i, C (r i) * (y i * ∏ j ∈ univ.erase i, p j)).eval l =
    -(r i * (y i).eval l * (∏ j ∈ univ.erase i, p j).eval l) := by
  have h1 : (∏ i, p i).eval l = 0 := by rw [← mul_prod_erase _ _ (mem_univ i), eval_mul, h, zero_mul]
  rw [eval_sub, eval_mul, h1, mul_zero, zero_sub, eval_finsetSum, sum_eq_single_of_mem i (mem_univ i) fun j _ hj => ?_]
  · simp only [eval_mul, eval_C]; ring
  · rw [← mul_prod_erase _ _ (mem_erase.2 ⟨hj.symm, mem_univ i⟩)]
    simp only [eval_mul, h]; ring

theorem deriv_prod_eval {i : ι} {l : ℝ} (h : (p i).eval l = 0) :
    (derivative (∏ i, p i)).eval l = (derivative (p i)).eval l * (∏ j ∈ univ.erase i, p j).eval l := by
  rw [← mul_prod_erase _ _ (mem_univ i), derivative_mul, eval_add, eval_mul, eval_mul, h, zero_mul, add_zero]

theorem erase_eval_ne (hsq : Squarefree (∏ i, p i)) {i : ι} {l : ℝ} (h : (p i).eval l = 0) : (∏ j ∈ univ.erase i, p j).eval l ≠ 0 := fun h1 => by
  refine not_isUnit_X_sub_C l (hsq _ ?_)
  rw [← mul_prod_erase _ _ (mem_univ i)]
  exact mul_dvd_mul (dvd_iff_isRoot.2 h) (dvd_iff_isRoot.2 h1)

theorem degree_hub_sum (hp : ∀ i, p i = nod (S i)) (hS : ∀ i, #(S i) = n i) (hy : ∀ i, (y i).degree < (n i : WithBot ℕ)) :
    (∑ i, C (r i) * (y i * ∏ j ∈ univ.erase i, p j)).degree < ((∑ i, n i : ℕ) : WithBot ℕ) := by
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i _ => (deg_C_mul_le _ _).trans_lt ?_)
  have h1 : (∏ j ∈ univ.erase i, p j).degree = ((∑ j ∈ univ.erase i, n j : ℕ) : WithBot ℕ) := by
    rw [degree_prod]; push_cast
    exact sum_congr rfl fun j _ => by rw [hp, Lagrange.degree_nodal, hS]
  rw [degree_mul, h1, ← add_sum_erase _ _ (mem_univ i)]
  push_cast
  exact WithBot.add_lt_add_right (by rw [← Nat.cast_sum]; exact WithBot.coe_ne_bot) (hy i)

theorem natDegree_prod_nod (hp : ∀ i, p i = nod (S i)) (hS : ∀ i, #(S i) = n i) : (∏ i, p i).Monic ∧ (∏ i, p i).natDegree = ∑ i, n i := by
  have h1 : ∀ i ∈ univ, (p i).Monic := fun i _ => by rw [hp]; exact Lagrange.nodal_monic
  exact ⟨monic_prod_of_monic _ _ h1, by rw [natDegree_prod_of_monic _ _ h1]; exact sum_congr rfl fun i _ => by rw [hp, Lagrange.natDegree_nodal, hS]⟩

theorem hub_monic (hp : ∀ i, p i = nod (S i)) (hS : ∀ i, #(S i) = n i) (hy : ∀ i, (y i).degree < (n i : WithBot ℕ)) :
    ((X - C c) * ∏ i, p i - ∑ i, C (r i) * (y i * ∏ j ∈ univ.erase i, p j)).Monic ∧
      ((X - C c) * ∏ i, p i - ∑ i, C (r i) * (y i * ∏ j ∈ univ.erase i, p j)).natDegree = 1 + ∑ i, n i := by
  obtain ⟨h1, h2⟩ := natDegree_prod_nod hp hS
  have h3 : ((X - C c) * ∏ i, p i).Monic := (monic_X_sub_C c).mul h1
  have h4 : ((X - C c) * ∏ i, p i).natDegree = 1 + ∑ i, n i := by rw [(monic_X_sub_C c).natDegree_mul h1, natDegree_X_sub_C, h2]
  have h5 : (∑ i, C (r i) * (y i * ∏ j ∈ univ.erase i, p j)).degree < ((X - C c) * ∏ i, p i).degree := by
    rw [degree_eq_natDegree h3.ne_zero, h4]
    exact (degree_hub_sum hp hS hy).trans (by exact_mod_cast (by omega : ∑ i, n i < 1 + ∑ i, n i))
  exact ⟨h3.sub_of_left h5, by rw [natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt h5), h4]⟩

/-- The polynomial of a hub is determined by its values at the zeros of the arms and by its second coefficient. -/
theorem hub_unique (hp : ∀ i, p i = nod (S i)) (hS : ∀ i, #(S i) = n i) (hsq : Squarefree (∏ i, p i)) (hy : ∀ i, (y i).degree < (n i : WithBot ℕ))
    {L : ℝ[X]} (hc : ((X - C c) * ∏ i, p i - L).degree < ((∑ i, n i : ℕ) : WithBot ℕ))
    (h : ∀ i, ∀ l ∈ S i, L.eval l = -(r i * (y i).eval l * (∏ j ∈ univ.erase i, p j).eval l)) :
    (X - C c) * ∏ i, p i - ∑ i, C (r i) * (y i * ∏ j ∈ univ.erase i, p j) = L := by
  have h0 : ∀ i, ∀ l ∈ S i, (p i).eval l = 0 := fun i l hl => by rw [hp]; exact eval_nod_mem hl
  have hdisj : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint S := fun i _ j _ hij => disjoint_left.2 fun l hi hj => by
    refine erase_eval_ne hsq (h0 i l hi) ?_
    rw [← mul_prod_erase _ _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩), eval_mul, h0 j l hj, zero_mul]
  have hcard : #(univ.biUnion S) = ∑ i, n i := by rw [card_biUnion hdisj]; exact sum_congr rfl fun i _ => hS i
  refine eq_of_degree_sub_lt_of_eval_finset_eq (univ.biUnion S) ?_ fun l hl => ?_
  · rw [hcard, sub_right_comm]
    exact (degree_sub_le _ _).trans_lt (max_lt hc (degree_hub_sum hp hS hy))
  · obtain ⟨i, -, hi⟩ := mem_biUnion.1 hl
    rw [hub_eval (h0 i l hi), h i l hi]

end hub

theorem armWt_pos {a : (Σ i, Fin (n i + 1)) → ℝ} (ha : ∀ e, 0 < a e) {i : ι} {j : ℕ} (hj : j < n i + 1) : 0 < armWt n a i j := by
  rw [armWt, armExt_of_lt n _ hj]; exact pow_pos (ha _) 2

theorem prod_armWt (a : (Σ i, Fin (n i + 1)) → ℝ) (i : ι) : ∏ j ∈ range (n i + 1), armWt n a i j = (∏ j, a ⟨i, j⟩) ^ 2 := by
  rw [← prod_pow, ← Fin.prod_univ_eq_prod_range (fun j => armWt n a i j)]
  exact prod_congr rfl fun j _ => armExt_of_lt n _ j.2

/-- The values of the polynomials of the two hubs at the zeros of the arms. -/
theorem hub_values {b : Bool ⊕ (Σ i, Fin (n i)) → ℝ} {a : (Σ i, Fin (n i + 1)) → ℝ} {i : ι} {l : ℝ} (h : (armPoly n b a i).eval l = 0) :
    (hubPolyL n b a).eval l * (hubPolyR n b a).eval l = (∏ j, a ⟨i, j⟩) ^ 2 * (∏ j ∈ univ.erase i, armPoly n b a j).eval l ^ 2 := by
  rw [hubPolyL, hubPolyR, hub_eval h, hub_eval h, ← prod_armWt, ← path_root _ _ h]; ring

/-- The sign of the polynomials of the hubs at the zeros of the arms. -/
theorem hub_sign {b : Bool ⊕ (Σ i, Fin (n i)) → ℝ} {a : (Σ i, Fin (n i + 1)) → ℝ} (ha : ∀ e, 0 < a e) (hsq : Squarefree (∏ i, armPoly n b a i))
    {l : ℝ} (h : (∏ i, armPoly n b a i).eval l = 0) : (hubPolyL n b a).eval l * (derivative (∏ i, armPoly n b a i)).eval l < 0 := by
  rw [eval_prod, prod_eq_zero_iff] at h
  obtain ⟨i, -, hi⟩ := h
  have h1 := erase_eval_ne hsq hi
  obtain ⟨S, -, h2, h3⟩ := path_forward (armPot n b i) (armWt n a i) (n i) fun j hj _ => armWt_pos ha (by omega)
  have hl : l ∈ S := by
    by_contra hl
    have h4 : (nod S).eval l ≠ 0 := Lagrange.eval_nodal_not_at_node fun m hm h => hl (h ▸ hm)
    rw [← h2] at h4; exact h4 hi
  have h4 := h3 l hl
  rw [← h2] at h4
  change 0 < _ * (derivative (armPoly n b a i)).eval l at h4
  have h5 := hub_values hi
  have h6 : (hubPolyR n b a).eval l * (derivative (∏ i, armPoly n b a i)).eval l < 0 := by
    rw [hubPolyR, hub_eval hi, deriv_prod_eval hi]
    have h7 : 0 < armWt n a i (n i) := armWt_pos ha (Nat.lt_succ_self _)
    have h8 : 0 < armWt n a i (n i) * ((pathInit (armPot n b i) (armWt n a i) (n i)).eval l * (derivative (armPoly n b a i)).eval l) *
      (∏ j ∈ univ.erase i, armPoly n b a j).eval l ^ 2 := by positivity
    linarith
  have h7 : 0 < ∏ j, a ⟨i, j⟩ := prod_pos fun j _ => ha _
  have h8 : 0 < (hubPolyL n b a).eval l * (hubPolyR n b a).eval l := by rw [h5]; positivity
  by_contra h9
  push Not at h9
  have h10 : (derivative (∏ i, armPoly n b a i)).eval l ≠ 0 := fun h => by rw [h, mul_zero] at h6; exact lt_irrefl _ h6
  have h11 : 0 < (hubPolyL n b a).eval l * (hubPolyR n b a).eval l * (derivative (∏ i, armPoly n b a i)).eval l ^ 2 := by positivity
  have h12 := mul_nonpos_of_nonneg_of_nonpos h9 h6.le
  linarith

/-- **Regrouping the zeros.** Suppose that the characteristic polynomials of the arms have no common zeros, and let `L * R` be a factorization into
monic polynomials of the same degree of the product of the characteristic polynomials of the graph without one hub. This factorization comes from
parameters with positive weights, the same arms and the same products of the weights along the arms if and only if `L` has the sign opposite to the
derivative of the product of the arms at all zeros of the arms. -/
theorem theta_regroup_iff {θ : (Bool ⊕ (Σ i, Fin (n i)) → ℝ) × ((Σ i, Fin (n i + 1)) → ℝ)} (hpos : ∀ e, 0 < θ.2 e)
    (hsq : Squarefree (∏ i, armPoly n θ.1 θ.2 i)) {L R : ℝ[X]} (hL : L.Monic) (hR : R.Monic) (hdeg : L.natDegree = R.natDegree)
    (hLR : L * R = hubPolyL n θ.1 θ.2 * hubPolyR n θ.1 θ.2) :
    (∃ θ' : (Bool ⊕ (Σ i, Fin (n i)) → ℝ) × ((Σ i, Fin (n i + 1)) → ℝ), (∀ e, 0 < θ'.2 e) ∧ (∀ i, armPoly n θ'.1 θ'.2 i = armPoly n θ.1 θ.2 i) ∧
      (∀ i, ∏ j, θ'.2 ⟨i, j⟩ = ∏ j, θ.2 ⟨i, j⟩) ∧ hubPolyL n θ'.1 θ'.2 = L ∧ hubPolyR n θ'.1 θ'.2 = R) ↔
    ∀ x, (∏ i, armPoly n θ.1 θ.2 i).eval x = 0 → L.eval x * (derivative (∏ i, armPoly n θ.1 θ.2 i)).eval x < 0 := by
  constructor
  · rintro ⟨θ', h1, h2, -, h3, -⟩ x hx
    have h4 : ∏ i, armPoly n θ'.1 θ'.2 i = ∏ i, armPoly n θ.1 θ.2 i := prod_congr rfl fun i _ => h2 i
    rw [← h4] at hsq hx ⊢
    rw [← h3]
    exact hub_sign h1 hsq hx
  intro hsgn
  choose S hS hpS hsS using fun i => path_forward (armPot n θ.1 i) (armWt n θ.2 i) (n i) fun j hj _ => armWt_pos hpos (by omega)
  change ∀ i, armPoly n θ.1 θ.2 i = nod (S i) at hpS
  set p := armPoly n θ.1 θ.2 with hp
  have h0 : ∀ i, ∀ l ∈ S i, (p i).eval l = 0 := fun i l hl => by rw [hpS]; exact eval_nod_mem hl
  have hA0 : ∀ i, ∀ l ∈ S i, (∏ i, p i).eval l = 0 := fun i l hl => by rw [← mul_prod_erase _ _ (mem_univ i), eval_mul, h0 i l hl, zero_mul]
  have hE : ∀ i, ∀ l ∈ S i, (∏ j ∈ univ.erase i, p j).eval l ≠ 0 := fun i l hl => erase_eval_ne hsq (h0 i l hl)
  -- the degrees
  have hmL : (hubPolyL n θ.1 θ.2).Monic ∧ (hubPolyL n θ.1 θ.2).natDegree = 1 + ∑ i, n i :=
    hub_monic hpS hS fun i => (degree_pathTail _ _ _).1
  have hmR : (hubPolyR n θ.1 θ.2).Monic ∧ (hubPolyR n θ.1 θ.2).natDegree = 1 + ∑ i, n i :=
    hub_monic hpS hS fun i => degree_pathInit _ _ _
  have hdL : L.natDegree = ∑ i, n i + 1 ∧ R.natDegree = ∑ i, n i + 1 := by
    have h1 := congrArg natDegree hLR
    rw [hL.natDegree_mul hR, hmL.1.natDegree_mul hmR.1, hmL.2, hmR.2] at h1
    omega
  obtain ⟨hAm, hAd⟩ := natDegree_prod_nod hpS hS
  obtain ⟨βL, hβL⟩ := exists_shift hAm hL hAd hdL.1
  obtain ⟨βR, hβR⟩ := exists_shift hAm hR hAd hdL.2
  -- the values at the zeros of the arms
  have hval : ∀ i, ∀ l ∈ S i, L.eval l * R.eval l = (∏ j, θ.2 ⟨i, j⟩) ^ 2 * (∏ j ∈ univ.erase i, p j).eval l ^ 2 := fun i l hl => by
    rw [← eval_mul, hLR, eval_mul, hub_values (h0 i l hl)]
  have hc : ∀ i, 0 < ∏ j, θ.2 ⟨i, j⟩ := fun i => prod_pos fun j _ => hpos _
  have hLRpos : ∀ i, ∀ l ∈ S i, 0 < L.eval l * R.eval l := fun i l hl => by
    rw [hval i l hl]; have := hc i; have := hE i l hl; positivity
  -- the arms
  let Q : ι → ℝ[X] := fun i => Lagrange.interpolate (S i) id fun l => -(R.eval l / (∏ j ∈ univ.erase i, p j).eval l)
  have hQd : ∀ i, (Q i).degree < (#(S i) : WithBot ℕ) := fun i => Lagrange.degree_interpolate_lt _ Function.injective_id.injOn
  have hQv : ∀ i, ∀ l ∈ S i, (Q i).eval l = -(R.eval l / (∏ j ∈ univ.erase i, p j).eval l) := fun i l hl =>
    Lagrange.eval_interpolate_at_node (v := id) _ Function.injective_id.injOn hl
  have hQs : ∀ i, ∀ l ∈ S i, 0 < (Q i).eval l * (derivative (nod (S i))).eval l := fun i l hl => by
    have h1 := hsgn l (hA0 i l hl)
    rw [deriv_prod_eval (h0 i l hl)] at h1
    have h2 := hE i l hl
    have h3 := hLRpos i l hl
    rw [hQv i l hl, ← hpS]
    set e := (∏ j ∈ univ.erase i, p j).eval l
    set d := (derivative (p i)).eval l
    have h4 : -(R.eval l / e) * d * (L.eval l ^ 2 * e ^ 2) = L.eval l * R.eval l * -(L.eval l * (d * e)) := by field_simp
    have h5 : L.eval l ≠ 0 := fun h => by rw [h, zero_mul] at h3; exact lt_irrefl _ h3
    have h6 : 0 < L.eval l ^ 2 * e ^ 2 := by positivity
    exact (mul_pos_iff_of_pos_right h6).1 (by rw [h4]; exact mul_pos h3 (neg_pos.2 h1))
  choose B W hW hBW hWQ using fun i => path_inverse (n i) (S i) (Q i) (hS i) (hS i ▸ hQd i) (hQs i)
  let W' : ι → ℕ → ℝ := fun i j => if j = 0 then (∏ j, θ.2 ⟨i, j⟩) ^ 2 / ∏ k ∈ range (n i), W i (k + 1) else W i j
  have hWp : ∀ i, 0 < ∏ k ∈ range (n i), W i (k + 1) := fun i => prod_pos fun k hk => hW i _ (by have := mem_range.1 hk; omega) (by omega)
  have hW'0 : ∀ i j, 1 ≤ j → W' i j = W i j := fun i j hj => ite_eq_right (by omega)
  have hW' : ∀ i j, j < n i + 1 → 0 < W' i j := fun i j hj => by
    by_cases h : j = 0
    · rw [show W' i j = _ from ite_eq_left h]; exact div_pos (pow_pos (hc i) 2) (hWp i)
    · rw [hW'0 i j (by omega)]; exact hW i j (by omega) (by omega)
  let b' : Bool ⊕ (Σ i, Fin (n i)) → ℝ := Sum.elim (fun s => if s then βR else βL) fun v => B v.1 v.2
  let a' : (Σ i, Fin (n i + 1)) → ℝ := fun e => √(W' e.1 e.2)
  have ha' : ∀ e, 0 < a' e := fun e => Real.sqrt_pos.2 (hW' _ _ e.2.2)
  have hpot : ∀ i, ∀ j < n i, armPot n b' i j = B i j := fun i j hj => by rw [armPot, thetaPos_succ n hj]; rfl
  have hwt : ∀ i j, j < n i + 1 → armWt n a' i j = W' i j := fun i j hj => by
    rw [armWt, armExt_of_lt n _ hj]; exact Real.sq_sqrt (hW' i j hj).le
  have hp' : ∀ i, armPoly n b' a' i = p i := fun i => by
    rw [armPoly, pathPoly_congr (hpot i) fun j hj h1 => (hwt i j (by omega)).trans (hW'0 i j h1), hBW, hpS]
  have hI' : ∀ i, C (armWt n a' i (n i)) * pathInit (armPot n b' i) (armWt n a' i) (n i) = Q i := fun i => by
    rw [pathInit_congr (hpot i) fun j hj h1 => (hwt i j (by omega)).trans (hW'0 i j h1), ← hWQ i]
    rcases Nat.eq_zero_or_pos (n i) with h | h
    · rw [show pathInit (B i) (W i) (n i) = 0 by rw [h]; rfl, mul_zero, mul_zero]
    · rw [hwt i _ (Nat.lt_succ_self _), hW'0 i _ h]
  have hprod : ∀ i, ∏ j, a' ⟨i, j⟩ = ∏ j, θ.2 ⟨i, j⟩ := fun i => by
    have h1 : (∏ j, a' ⟨i, j⟩) ^ 2 = (∏ j, θ.2 ⟨i, j⟩) ^ 2 := by
      rw [← prod_armWt, prod_congr rfl fun j hj => hwt i j (mem_range.1 hj), prod_range_succ', prod_congr rfl fun j _ => hW'0 i (j + 1) (by omega),
        ite_eq_left rfl, mul_div_cancel₀ _ (hWp i).ne']
    exact (pow_left_inj₀ (prod_nonneg fun j _ => (ha' _).le) (hc i).le two_ne_zero).1 h1
  have hpf : armPoly n b' a' = p := funext hp'
  have hRR : hubPolyR n b' a' = R := by
    rw [hubPolyR, hpf]
    refine hub_unique hpS hS hsq (fun i => degree_pathInit _ _ _) hβR fun i l hl => ?_
    have h1 := congrArg (eval l) (hI' i)
    rw [eval_mul, eval_C, hQv i l hl] at h1
    rw [h1, neg_mul, neg_neg, div_mul_cancel₀ _ (hE i l hl)]
  have hLL : hubPolyL n b' a' = L := by
    have h2 : ∀ i, ∀ l ∈ S i, (hubPolyL n b' a').eval l = L.eval l := fun i l hl => by
      have h3 := hub_values (n := n) (b := b') (a := a') (i := i) (l := l) (by rw [hp']; exact h0 i l hl)
      rw [hRR, hprod, hpf, ← hval i l hl] at h3
      have h4 : R.eval l ≠ 0 := fun h => by have := hLRpos i l hl; rw [h, mul_zero] at this; exact lt_irrefl _ this
      exact mul_right_cancel₀ h4 h3
    have h5 := h2
    rw [hubPolyL, hpf] at h5 ⊢
    refine hub_unique hpS hS hsq (fun i => (degree_pathTail _ _ _).1) hβL fun i l hl => ?_
    rw [← h5 i l hl, hub_eval (h0 i l hl)]
  exact ⟨(b', a'), ha', hp', hprod, hLL, hRR⟩

/-- **Partners from a regrouping of the zeros.** If the characteristic polynomials of the arms have no common zeros, then every factorization `L * R` as in
`theta_regroup_iff` with the right signs is realized by a parameter in the IsoDOS set. -/
theorem theta_regroup {θ : (Bool ⊕ (Σ i, Fin (n i)) → ℝ) × ((Σ i, Fin (n i + 1)) → ℝ)} (hpos : ∀ e, 0 < θ.2 e)
    (hsq : Squarefree (∏ i, armPoly n θ.1 θ.2 i)) {L R : ℝ[X]} (hL : L.Monic) (hR : R.Monic) (hdeg : L.natDegree = R.natDegree)
    (hLR : L * R = hubPolyL n θ.1 θ.2 * hubPolyR n θ.1 θ.2)
    (hsgn : ∀ x, (∏ i, armPoly n θ.1 θ.2 i).eval x = 0 → L.eval x * (derivative (∏ i, armPoly n θ.1 θ.2 i)).eval x < 0) :
    ∃ θ' ∈ (theta n).isoDos θ, (∀ i, armPoly n θ'.1 θ'.2 i = armPoly n θ.1 θ.2 i) ∧ (∀ i, ∏ j, θ'.2 ⟨i, j⟩ = ∏ j, θ.2 ⟨i, j⟩) ∧
      hubPolyL n θ'.1 θ'.2 = L ∧ hubPolyR n θ'.1 θ'.2 = R := by
  obtain ⟨θ', h1, h2, h3, h4, h5⟩ := (theta_regroup_iff hpos hsq hL hR hdeg hLR).2 hsgn
  exact ⟨θ', theta_partners n h1 h2 h3 (by rw [h4, h5, hLR]), h2, h3, h4, h5⟩

end Multigraph

end IsoDos
