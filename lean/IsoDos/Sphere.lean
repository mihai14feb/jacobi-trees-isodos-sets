import IsoDos.Moments
import IsoDos.Theta
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt

/-!
# A sphere in the IsoDOS set of `K_{2,k}`

`theta fun _ : Fin (m + 1) => 1` is the complete bipartite graph `K_{2,m+1}`. If the potentials at the `m + 1` middle vertices are equal, then
the IsoDOS set contains a sphere of dimension `m - 1` through the given parameter, unless the squares of the weights at the two hubs are proportional.
-/

open Finset Topology

namespace IsoDos

/-! ### The level set of a sum of reciprocals -/

section Level

variable {m : ℕ} (s : ℝ)

/-- The point with coordinates `x` and the last coordinate such that the sum is `s`. -/
def lift (x : EuclideanSpace ℝ (Fin m)) : Fin (m + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) (fun i => x i) (s - ∑ i, x i)

theorem lift_castSucc (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) : lift s x i.castSucc = x i := by simp [lift]
theorem lift_last (x : EuclideanSpace ℝ (Fin m)) : lift s x (Fin.last m) = s - ∑ i, x i := by simp [lift]

theorem sum_lift (x : EuclideanSpace ℝ (Fin m)) : ∑ i, lift s x i = s := by
  rw [Fin.sum_univ_castSucc, lift_last, sum_congr rfl fun i _ => lift_castSucc s x i]; ring

theorem continuous_lift (i : Fin (m + 1)) : Continuous fun x : EuclideanSpace ℝ (Fin m) => lift s x i := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [lift_last]; fun_prop
  · simp only [lift_castSucc]; fun_prop

theorem lift_combo {r r' : ℝ} (hr : r + r' = 1) (x y : EuclideanSpace ℝ (Fin m)) (i : Fin (m + 1)) :
    lift s (r • x + r' • y) i = r * lift s x i + r' * lift s y i := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [lift_last, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    linear_combination (-s) * hr
  · simp [lift_castSucc]

theorem exists_lift {v : Fin (m + 1) → ℝ} (hv : ∑ i, v i = s) : ∃ x : EuclideanSpace ℝ (Fin m), lift s x = v := by
  refine ⟨WithLp.toLp 2 fun i => v i.castSucc, funext fun i => ?_⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [lift_last, ← hv, Fin.sum_univ_castSucc]; simp
  · rw [lift_castSucc]

variable (κ : Fin (m + 1) → ℝ) (t : ℝ)

/-- The open convex set that is bounded by the level set. -/
def region : Set (EuclideanSpace ℝ (Fin m)) := {x | (∀ i, 0 < lift s x i) ∧ ∑ i, κ i / lift s x i < t}

variable {κ} (hκ : ∀ i, 0 < κ i)

theorem div_combo {k x y r r' : ℝ} (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (hr : 0 ≤ r) (hr' : 0 ≤ r') (h : r + r' = 1) :
    0 < r * x + r' * y ∧ k / (r * x + r' * y) ≤ r * (k / x) + r' * (k / y) := by
  have h1 : 0 < r * x + r' * y := by
    rcases hr.eq_or_lt with rfl | h2
    · rw [zero_add] at h; rw [h]; linarith
    · have := mul_pos h2 hx; have := mul_nonneg hr' hy.le; linarith
  refine ⟨h1, ?_⟩
  rw [div_le_iff₀ h1, ← sub_nonneg]
  have h2 : (r * (k / x) + r' * (k / y)) * (r * x + r' * y) - k = k * (r * r') * (x - y) ^ 2 / (x * y) := by
    obtain rfl : r' = 1 - r := by linarith
    field_simp; ring
  rw [h2]; positivity

include hκ

theorem combo_mem {x y : EuclideanSpace ℝ (Fin m)} (hx : ∀ i, 0 < lift s x i) (hxt : ∑ i, κ i / lift s x i ≤ t) (hy : y ∈ region s κ t)
    {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 < r') (h : r + r' = 1) : r • x + r' • y ∈ region s κ t := by
  have h1 := fun i => div_combo (hκ i) (hx i) (hy.1 i) hr hr'.le h
  refine ⟨fun i => by rw [lift_combo s h]; exact (h1 i).1, ?_⟩
  calc ∑ i, κ i / lift s (r • x + r' • y) i ≤ ∑ i, (r * (κ i / lift s x i) + r' * (κ i / lift s y i)) :=
        sum_le_sum fun i _ => by rw [lift_combo s h]; exact (h1 i).2
    _ = r * ∑ i, κ i / lift s x i + r' * ∑ i, κ i / lift s y i := by rw [sum_add_distrib, mul_sum, mul_sum]
    _ < r * t + r' * t := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hxt hr) (mul_lt_mul_of_pos_left hy.2 hr')
    _ = t := by rw [← add_mul, h, one_mul]

theorem convex_region : Convex ℝ (region s κ t) := by
  intro x hx y hy r r' hr hr' h
  rcases hr'.eq_or_lt with rfl | h1
  · rw [add_zero] at h; rw [h]; simpa using hx
  · exact combo_mem s t hκ hx.1 hx.2.le hy hr h1 h

omit hκ in
theorem isOpen_region : IsOpen (region s κ t) := by
  have h1 : IsOpen {x : EuclideanSpace ℝ (Fin m) | ∀ i, 0 < lift s x i} := by
    simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_lift s i)
  have h2 : ContinuousOn (fun x => ∑ i, κ i / lift s x i) {x : EuclideanSpace ℝ (Fin m) | ∀ i, 0 < lift s x i} :=
    continuousOn_finsetSum _ fun i _ => continuousOn_const.div (continuous_lift s i).continuousOn fun x hx => (hx i).ne'
  exact h2.isOpen_inter_preimage h1 isOpen_Iio

omit hκ in
theorem isBounded_region : Bornology.IsBounded (region s κ t) := by
  refine isBounded_iff_forall_norm_le.2 ⟨√(∑ _i : Fin m, s ^ 2), fun x hx => ?_⟩
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (sum_le_sum fun i _ => ?_)
  have h1 := hx.1 i.castSucc
  have h2 : lift s x i.castSucc ≤ s := by
    conv_rhs => rw [← sum_lift s x]
    exact single_le_sum (f := lift s x) (fun j _ => (hx.1 j).le) (mem_univ _)
  rw [lift_castSucc] at h1 h2
  rw [Real.norm_eq_abs, sq_abs]
  exact pow_le_pow_left₀ h1.le h2 2

theorem mem_frontier_region {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ frontier (region s κ t)) : (∀ i, 0 < lift s x i) ∧ ∑ i, κ i / lift s x i = t := by
  have h1 : x ∈ closure (region s κ t) := frontier_subset_closure hx
  have h2 : x ∉ region s κ t := fun h => by
    have := hx.2
    rw [(isOpen_region s t).interior_eq] at this; exact this h
  have h3 : ∀ i, κ i ≤ t * lift s x i := fun i => by
    refine closure_minimal (s := region s κ t) (t := {x | κ i ≤ t * lift s x i}) (fun y hy => ?_)
      (isClosed_le continuous_const (continuous_const.mul (continuous_lift s i))) h1
    have h4 : κ i / lift s y i ≤ t := (single_le_sum (f := fun j => κ j / lift s y j) (fun j _ => (div_pos (hκ j) (hy.1 j)).le) (mem_univ i)).trans hy.2.le
    exact (div_le_iff₀ (hy.1 i)).1 h4
  have h0 : ∀ i, 0 ≤ lift s x i := fun i => closure_minimal (s := region s κ t) (t := {x | 0 ≤ lift s x i}) (fun y hy => (hy.1 i).le)
    (isClosed_le continuous_const (continuous_lift s i)) h1
  have h5 : ∀ i, 0 < lift s x i := fun i => (h0 i).lt_of_ne fun h => by
    have := h3 i; rw [← h, mul_zero] at this; exact absurd (hκ i) (not_lt.2 this)
  refine ⟨h5, le_antisymm ?_ (not_lt.1 fun h => h2 ⟨h5, h⟩)⟩
  have h6 : ContinuousAt (fun x => ∑ i, κ i / lift s x i) x :=
    tendsto_finsetSum _ fun i _ => (continuousAt_const.div (continuous_lift s i).continuousAt (h5 i).ne')
  exact h6.continuousWithinAt.closure_le h1 continuousWithinAt_const fun y hy => hy.2.le

theorem mem_frontier_of_eq {x y : EuclideanSpace ℝ (Fin m)} (hx : ∀ i, 0 < lift s x i) (hxt : ∑ i, κ i / lift s x i = t) (hy : y ∈ region s κ t) :
    x ∈ frontier (region s κ t) := by
  refine ⟨?_, fun h => by rw [(isOpen_region s t).interior_eq] at h; exact h.2.ne hxt⟩
  have h1 : Filter.Tendsto (fun r : ℝ => (1 - r) • x + r • y) (𝓝[>] 0) (𝓝 x) := by
    have : ContinuousAt (fun r : ℝ => (1 - r) • x + r • y) 0 := by fun_prop
    have h2 := this.tendsto
    simp only [sub_zero, one_smul, zero_smul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r hr
  exact combo_mem s t hκ hx hxt.le hy (by linarith [hr.2]) hr.1 (by ring)

end Level

/-- If the squares are not in the critical position, there is a point with a smaller sum. -/
theorem exists_smaller {k : ℕ} {κ v : Fin k → ℝ} (hv : ∀ i, 0 < v i) {i j : Fin k} (hij : κ j / v j ^ 2 < κ i / v i ^ 2) :
    ∃ v' : Fin k → ℝ, (∀ l, 0 < v' l) ∧ ∑ l, v' l = ∑ l, v l ∧ ∑ l, κ l / v' l < ∑ l, κ l / v l := by
  have hne : i ≠ j := by rintro rfl; exact lt_irrefl _ hij
  have h1 : ContinuousAt (fun r : ℝ => κ i / (v i * (v i + r)) - κ j / (v j * (v j - r))) 0 := by
    refine ContinuousAt.sub ?_ ?_ <;> refine continuousAt_const.div (by fun_prop) ?_
    · simpa using (hv i).ne'
    · simpa using (hv j).ne'
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < κ i / (v i * (v i + r)) - κ j / (v j * (v j - r)) := by
    refine (h1.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds ?_)
    simp only [add_zero, sub_zero, ← sq]; linarith
  obtain ⟨r, h3, hr0, hrj⟩ := (h2.and (Ioo_mem_nhdsGT (hv j))).exists
  have hi := hv i
  have hj := hv j
  set d : Fin k → ℝ := fun l => (if l = i then r else 0) - if l = j then r else 0 with hd
  have hdi : d i = r := by simp [hd, hne]
  have hdj : d j = -r := by simp [hd, hne.symm]
  have hdl : ∀ l, l ≠ i → l ≠ j → d l = 0 := fun l h h' => by simp [hd, h, h']
  refine ⟨fun l => v l + d l, fun l => ?_, ?_, ?_⟩
  · change 0 < v l + d l
    by_cases h : l = i
    · rw [h, hdi]; linarith
    by_cases h' : l = j
    · rw [h', hdj]; linarith
    · rw [hdl l h h', add_zero]; exact hv l
  · rw [sum_add_distrib]; simp [hd, sum_sub_distrib]
  · rw [← sub_neg, ← sum_sub_distrib]
    have h4 : ∀ l, l ∉ ({i, j} : Finset (Fin k)) → κ l / (v l + d l) - κ l / v l = 0 := fun l hl => by
      simp only [mem_insert, mem_singleton, not_or] at hl
      rw [hdl l hl.1 hl.2, add_zero, sub_self]
    rw [← sum_subset (subset_univ {i, j}) fun l _ hl => h4 l hl, sum_pair hne, hdi, hdj]
    have h5 : κ i / (v i + r) - κ i / v i + (κ j / (v j + -r) - κ j / v j) = -r * (κ i / (v i * (v i + r)) - κ j / (v j * (v j - r))) := by
      have h6 : v i + r ≠ 0 := by linarith
      have h7 : v j - r ≠ 0 := by linarith
      rw [← sub_eq_add_neg]
      field_simp; ring
    rw [h5]; nlinarith

namespace Multigraph

variable {m : ℕ}

/-- The graph `K_{2,m+1}`: two hubs and `m + 1` middle vertices. -/
abbrev bipartiteTwo (m : ℕ) := theta fun _ : Fin (m + 1) => 1

theorem bipartiteTwo_moments {b : Bool ⊕ (Σ _ : Fin (m + 1), Fin 1) → ℝ} {a a' : (Σ _ : Fin (m + 1), Fin 2) → ℝ} {β : ℝ} (hb : ∀ i, b (.inr i) = β)
    (h1 : ∀ i, a' ⟨i, 0⟩ ^ 2 * a' ⟨i, 1⟩ ^ 2 = a ⟨i, 0⟩ ^ 2 * a ⟨i, 1⟩ ^ 2) (h2 : ∑ i, a' ⟨i, 0⟩ ^ 2 = ∑ i, a ⟨i, 0⟩ ^ 2)
    (h3 : ∑ i, a' ⟨i, 1⟩ ^ 2 = ∑ i, a ⟨i, 1⟩ ^ 2) (k : ℕ) :
    ∑ v, (bipartiteTwo m).walkMoment v b (fun γ => a' γ.1) k = ∑ v, (bipartiteTwo m).walkMoment v b (fun γ => a γ.1) k := by
  have hP : ∀ (a : (Σ _ : Fin (m + 1), Fin 2) → ℝ) (i : Fin (m + 1)), armP (armPot (fun _ => 1) b i) (armWt (fun _ => 1) a i) 1 = 1 - PowerSeries.X * PowerSeries.C β := fun a i => by
    rw [armP, armPot, thetaPos_succ (fun _ : Fin (m + 1) => 1) (i := i) Nat.zero_lt_one, hb]
  have hw0 : ∀ (a : (Σ _ : Fin (m + 1), Fin 2) → ℝ) (i : Fin (m + 1)), armWt (fun _ => 1) a i 0 = a ⟨i, 0⟩ ^ 2 := fun a i => armExt_of_lt (fun _ => 1) _ (by norm_num)
  have hw1 : ∀ (a : (Σ _ : Fin (m + 1), Fin 2) → ℝ) (i : Fin (m + 1)), armWt (fun _ => 1) a i 1 = a ⟨i, 1⟩ ^ 2 := fun a i => armExt_of_lt (fun _ => 1) _ (by norm_num)
  have hR1 : ∀ b w : ℕ → ℝ, armR b w 1 = 1 := fun _ _ => rfl
  have hL : hubL (fun _ => 1) b a' = hubL (fun _ => 1) b a := by
    simp only [hubL, hP, hw0, armQ, prod_const, card_erase_of_mem (mem_univ _), mul_one, ← sum_mul, ← map_sum, h2]
  have hR : hubR (fun _ => 1) b a' = hubR (fun _ => 1) b a := by
    simp only [hubR, hP, hw1, hR1, prod_const, card_erase_of_mem (mem_univ _), mul_one, ← sum_mul, ← map_sum, h3]
  refine theta_moments (fun _ => 1) (fun i => by rw [hP, hP]) (fun i => ?_) (by rw [hL, hR]) k
  simp only [prod_range_succ, prod_range_zero, one_mul, hw0, hw1, h1]

/-- **A sphere in the IsoDOS set.** On `K_{2,m+1}` with equal potentials at the middle vertices, the IsoDOS set contains an embedded sphere of
dimension `m - 1` through the given parameter, unless the squares of the weights at the two hubs are proportional. -/
theorem sphere_isoDos {θ : (Bool ⊕ (Σ _ : Fin (m + 1), Fin 1) → ℝ) × ((Σ _ : Fin (m + 1), Fin 2) → ℝ)} (hpos : ∀ e, 0 < θ.2 e) {β : ℝ}
    (hb : ∀ i, θ.1 (.inr i) = β) (hne : ∃ i j, θ.2 ⟨i, 0⟩ * θ.2 ⟨j, 1⟩ ≠ θ.2 ⟨j, 0⟩ * θ.2 ⟨i, 1⟩) :
    ∃ φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 → (Bool ⊕ (Σ _ : Fin (m + 1), Fin 1) → ℝ) × ((Σ _ : Fin (m + 1), Fin 2) → ℝ),
      IsEmbedding φ ∧ Set.range φ ⊆ (bipartiteTwo m).isoDos θ ∧ θ ∈ Set.range φ := by
  obtain ⟨b, a⟩ := θ
  dsimp only at hpos hb hne
  set v : Fin (m + 1) → ℝ := fun i => a ⟨i, 0⟩ ^ 2 with hvdef
  set κ : Fin (m + 1) → ℝ := fun i => a ⟨i, 0⟩ ^ 2 * a ⟨i, 1⟩ ^ 2 with hκdef
  set s := ∑ i, v i with hs
  set t := ∑ i, a ⟨i, 1⟩ ^ 2 with ht
  have hv : ∀ i, 0 < v i := fun i => pow_pos (hpos _) 2
  have hκ : ∀ i, 0 < κ i := fun i => mul_pos (hv i) (pow_pos (hpos _) 2)
  have hκv : ∀ i, κ i / v i = a ⟨i, 1⟩ ^ 2 := fun i => mul_div_cancel_left₀ _ (hv i).ne'
  obtain ⟨x, hx⟩ := exists_lift s (v := v) rfl
  have hxt : ∑ i, κ i / lift s x i = t := by rw [hx]; exact sum_congr rfl fun i _ => hκv i
  -- a point inside
  have hin : ∃ y, y ∈ region s κ t := by
    obtain ⟨i, j, hij⟩ : ∃ i j, κ j / v j ^ 2 < κ i / v i ^ 2 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨i, j, hij⟩ := hne
      have h1 : κ i / v i ^ 2 = κ j / v j ^ 2 := le_antisymm (hcon i j) (hcon j i)
      have h2 := hpos ⟨i, 0⟩; have h3 := hpos ⟨j, 0⟩; have h4 := hpos ⟨i, 1⟩; have h5 := hpos ⟨j, 1⟩
      refine hij ?_
      have h6 : (a ⟨i, 0⟩ * a ⟨j, 1⟩) ^ 2 = (a ⟨j, 0⟩ * a ⟨i, 1⟩) ^ 2 := by
        simp only [hκdef, hvdef] at h1
        rw [div_eq_div_iff (by positivity) (by positivity)] at h1
        have h7 : a ⟨i, 0⟩ ^ 2 * a ⟨j, 0⟩ ^ 2 ≠ 0 := by positivity
        refine mul_left_cancel₀ h7 ?_
        linear_combination -h1
      exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 h6
    obtain ⟨v', h1, h2, h3⟩ := exists_smaller hv hij
    obtain ⟨y, hy⟩ := exists_lift s h2
    refine ⟨y, by rw [hy]; exact h1, ?_⟩
    rw [hy]; exact h3.trans_eq (sum_congr rfl fun i _ => hκv i)
  obtain ⟨y, hy⟩ := hin
  have hop := isOpen_region s t (κ := κ)
  obtain ⟨h, -, -, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall (convex_region s t hκ) ⟨y, by rwa [hop.interior_eq]⟩
    (isBounded_region s t)
  have hmem : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1, h.symm p ∈ frontier (region s κ t) := fun p => by
    obtain ⟨z, hz, hzp⟩ : (p : EuclideanSpace ℝ (Fin m)) ∈ h '' frontier (region s κ t) := hfr.symm ▸ p.2
    rw [← hzp, h.symm_apply_apply]; exact hz
  have hfront := fun p => mem_frontier_region s t hκ (hmem p)
  let w : EuclideanSpace ℝ (Fin m) → (Σ _ : Fin (m + 1), Fin 2) → ℝ := fun z e => if e.2 = 0 then √(lift s z e.1) else √(κ e.1 / lift s z e.1)
  have hw0 : ∀ z i, w z ⟨i, 0⟩ = √(lift s z i) := fun z i => rfl
  have hw1 : ∀ z i, w z ⟨i, 1⟩ = √(κ i / lift s z i) := fun z i => rfl
  refine ⟨fun p => (b, w (h.symm p)), ?_, ?_, ?_⟩
  · let g : (Bool ⊕ (Σ _ : Fin (m + 1), Fin 1) → ℝ) × ((Σ _ : Fin (m + 1), Fin 2) → ℝ) → EuclideanSpace ℝ (Fin m) :=
      fun θ => WithLp.toLp 2 fun i => θ.2 ⟨i.castSucc, 0⟩ ^ 2
    have hg : Continuous g := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ((continuous_apply _).comp continuous_snd).pow 2)
    have hc : Continuous fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 => h.symm p := h.symm.continuous.comp continuous_subtype_val
    refine IsEmbedding.of_comp (continuous_const.prodMk (continuous_pi fun e => ?_)) hg ?_
    · obtain ⟨i, j⟩ := e
      refine Fin.cases ?_ (fun j => ?_) j
      · exact Real.continuous_sqrt.comp ((continuous_lift s i).comp hc)
      · have : j = 0 := Subsingleton.elim _ _
        subst this
        exact Real.continuous_sqrt.comp (continuous_const.div ((continuous_lift s i).comp hc) fun p => ((hfront p).1 i).ne')
    · have h1 : (g ∘ fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 => (b, w (h.symm p))) = h.symm ∘ Subtype.val := by
        funext p
        ext i
        change w (h.symm p) ⟨i.castSucc, 0⟩ ^ 2 = h.symm p i
        rw [hw0, Real.sq_sqrt ((hfront p).1 _).le, lift_castSucc]
      rw [h1]; exact h.symm.isEmbedding.comp IsEmbedding.subtypeVal
  · rintro _ ⟨p, rfl⟩
    obtain ⟨h1, h2⟩ := hfront p
    have h3 : ∀ i, 0 < κ i / lift s (h.symm p) i := fun i => div_pos (hκ i) (h1 i)
    refine ⟨fun e => ?_, ((bipartiteTwo m).dos_eq_iff _ _ _ _).2 (bipartiteTwo_moments hb (fun i => ?_) ?_ ?_)⟩
    · change 0 < w _ e
      simp only [w]; split_ifs
      · exact Real.sqrt_pos.2 (h1 _)
      · exact Real.sqrt_pos.2 (h3 _)
    · dsimp only
      rw [hw0, hw1, Real.sq_sqrt (h1 i).le, Real.sq_sqrt (h3 i).le, mul_div_cancel₀ _ (h1 i).ne']
    · dsimp only
      rw [sum_congr rfl fun i _ => by rw [hw0, Real.sq_sqrt (h1 i).le], sum_lift]
    · dsimp only
      rw [sum_congr rfl fun i _ => by rw [hw1, Real.sq_sqrt (h3 i).le], h2]
  · have h1 : x ∈ frontier (region s κ t) := mem_frontier_of_eq s t hκ (by rw [hx]; exact hv) hxt hy
    have h2 : h x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := by rw [← hfr]; exact ⟨x, h1, rfl⟩
    refine ⟨⟨h x, h2⟩, Prod.ext rfl (funext fun ⟨i, j⟩ => ?_)⟩
    change w (h.symm (h x)) ⟨i, j⟩ = a ⟨i, j⟩
    rw [h.symm_apply_apply]
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [hw0, hx]; exact Real.sqrt_sq (hpos _).le
    · have : j = 0 := Subsingleton.elim _ _
      subst this
      change w x ⟨i, 1⟩ = a ⟨i, 1⟩
      rw [hw1, hx, hκv]; exact Real.sqrt_sq (hpos _).le

end Multigraph

end IsoDos
