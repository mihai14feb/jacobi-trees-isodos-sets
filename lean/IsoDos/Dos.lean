import IsoDos.Series
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# The periodic Jacobi operator on the universal cover and its density of states

The universal cover of `G` with base vertex `v₀` is the tree of nonbacktracking walks that start at `v₀`. For a potential `b` and weights `a`
the operator acts on square summable functions on this tree by
`(H ψ) x = b (end of x) * ψ x + ∑ (γ starts at the end of x), a γ * ψ (x continued along γ)`; see `jacobi_apply`.

The density of states is the average over the vertices `v` of `G` of the spectral measure of `H` at a lift of `v`. It is a compactly supported
measure, so it is determined by the integrals of continuous functions, and these are given by the functional calculus; see `dos`.
-/

open Finset
open scoped InnerProductSpace

namespace IsoDos

/-- Square summable complex functions. -/
noncomputable abbrev L2 (I : Type*) := lp (fun _ : I => ℂ) 2

section Pull

variable {I : Type*}

theorem memL2_iff {f : I → ℂ} : Memℓp f 2 ↔ Summable fun i => ‖f i‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]; simp

theorem L2.summable (x : L2 I) : Summable fun i => ‖x i‖ ^ 2 := memL2_iff.1 (lp.memℓp x)

theorem L2.norm_sq (x : L2 I) : ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
  simpa using h

theorem L2.sum_apply {ι : Type*} (s : Finset ι) (f : ι → L2 I) (i : I) : (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := by
  rw [lp.coeFn_sum, Finset.sum_apply]

variable (s : I → Prop) [DecidablePred s] (g : I → I)

theorem pull_sq (x : L2 I) : (fun i => ‖if s i then x (g i) else 0‖ ^ 2) = Set.indicator {i | s i} fun i => ‖x (g i)‖ ^ 2 := by
  funext i
  by_cases h : s i <;> simp [h, Set.indicator]

/-- The function `i ↦ x (g i)` on the set `s`, zero outside `s`; the map `g` is injective on `s`. -/
noncomputable def pullFun (hg : ∀ i j, s i → s j → g i = g j → i = j) (x : L2 I) : L2 I :=
  ⟨fun i => if s i then x (g i) else 0, memL2_iff.2 <| by
    rw [pull_sq, ← summable_subtype_iff_indicator]
    exact (L2.summable x).comp_injective (i := fun i : {i | s i} => g i) fun i j hij => Subtype.ext (hg i j i.2 j.2 hij)⟩

theorem norm_pullFun_le (hg : ∀ i j, s i → s j → g i = g j → i = j) (x : L2 I) : ‖pullFun s g hg x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [L2.norm_sq, L2.norm_sq]
  change ∑' i, ‖if s i then x (g i) else 0‖ ^ 2 ≤ _
  rw [pull_sq, ← _root_.tsum_subtype]
  exact tsum_comp_le_tsum_of_inj (L2.summable x) (fun i => sq_nonneg _) (i := fun i : {i | s i} => g i)
    fun i j hij => Subtype.ext (hg i j i.2 j.2 hij)

/-- The operator `x ↦ (i ↦ x (g i))`, cut off outside the set `s`. -/
noncomputable def pullOp (hg : ∀ i j, s i → s j → g i = g j → i = j) : L2 I →L[ℂ] L2 I :=
  LinearMap.mkContinuous
    { toFun := pullFun s g hg
      map_add' := fun x y => by
        ext i
        change (if s i then (x + y) (g i) else 0) = (if s i then x (g i) else 0) + if s i then y (g i) else 0
        by_cases h : s i <;> simp [h]
      map_smul' := fun a x => by
        ext i
        change (if s i then (a • x) (g i) else 0) = a * if s i then x (g i) else 0
        by_cases h : s i <;> simp [h] }
    1 fun x => by rw [one_mul]; exact norm_pullFun_le s g hg x

theorem pullOp_apply (hg : ∀ i j, s i → s j → g i = g j → i = j) (x : L2 I) (i : I) :
    pullOp s g hg x i = if s i then x (g i) else 0 := rfl

variable {s g} in
theorem star_pullOp {s' : I → Prop} [DecidablePred s'] {g' : I → I} (hg : ∀ i j, s i → s j → g i = g j → i = j)
    (hg' : ∀ i j, s' i → s' j → g' i = g' j → i = j) (h1 : ∀ i, s i → s' (g i) ∧ g' (g i) = i) (h2 : ∀ i, s' i → s (g' i) ∧ g (g' i) = i) :
    star (pullOp s g hg) = pullOp s' g' hg' := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine Eq.symm ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_)
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have e1 : ∀ i, ⟪pullOp s' g' hg' x i, y i⟫_ℂ = Set.indicator {i | s' i} (fun i => ⟪x (g' i), y i⟫_ℂ) i := fun i => by
    rw [pullOp_apply]
    by_cases h : s' i <;> simp [h, Set.indicator]
  have e2 : ∀ i, ⟪x i, pullOp s g hg y i⟫_ℂ = Set.indicator {i | s i} (fun i => ⟪x i, y (g i)⟫_ℂ) i := fun i => by
    rw [pullOp_apply]
    by_cases h : s i <;> simp [h, Set.indicator]
  rw [tsum_congr e1, tsum_congr e2, ← _root_.tsum_subtype, ← _root_.tsum_subtype]
  let e : {i | s' i} ≃ {i | s i} := ⟨fun i => ⟨g' i, (h2 i i.2).1⟩, fun i => ⟨g i, (h1 i i.2).1⟩, fun i => Subtype.ext (h2 i i.2).2,
    fun i => Subtype.ext (h1 i i.2).2⟩
  rw [← e.tsum_eq]
  refine tsum_congr fun i => ?_
  change _ = ⟪x (g' i), y (g (g' i))⟫_ℂ
  rw [(h2 i i.2).2]

theorem isSelfAdjoint_combination {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype ι] [Fintype κ]
    (r : ι → ℝ) (T : ι → H →L[ℂ] H) (hT : ∀ i, star (T i) = T i) (t : κ → ℝ) (U : κ → H →L[ℂ] H) (σ : κ ≃ κ) (hU : ∀ k, star (U k) = U (σ k))
    (ht : ∀ k, t (σ k) = t k) : IsSelfAdjoint (∑ i, (r i : ℂ) • T i + ∑ k, (t k : ℂ) • U k) := by
  rw [isSelfAdjoint_iff, star_add, star_sum, star_sum]
  congr 1
  · exact sum_congr rfl fun i _ => by rw [star_smul, hT]; simp
  · rw [← σ.sum_comp fun k => (t k : ℂ) • U k]
    exact sum_congr rfl fun k _ => by rw [star_smul, hU, ht]; simp

end Pull

section Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The integral of the continuous function `f` against the spectral measure of the self-adjoint operator `T` at the vector `δ`, that is,
`⟨δ, f(T) δ⟩` with the continuous functional calculus. -/
noncomputable def specInt (T : H →L[ℂ] H) (δ : H) (f : ℝ → ℝ) : ℝ := RCLike.re ⟪δ, cfc f T δ⟫_ℂ

theorem specInt_pow {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (δ : H) (k : ℕ) : specInt T δ (fun x => x ^ k) = RCLike.re ⟪δ, (T ^ k) δ⟫_ℂ := by
  rw [specInt, cfc_pow_id (R := ℝ) T k hT]

end Spectral

namespace Multigraph

variable {V E : Type*} (G : Multigraph V E)

/-- The vertices of the universal cover with base vertex `v₀`: nonbacktracking walks that start at `v₀`. -/
abbrev Cover (v₀ : V) := {x : List (E × Bool) // G.IsWalk v₀ x}

variable {G} {v₀ : V}

/-- The base point of the cover, a lift of `v₀`. -/
def Cover.root : G.Cover v₀ := ⟨[], trivial⟩

variable [DecidableEq E] [DecidableEq V]

/-- The neighbor of `x` along the dart `γ`. -/
def Cover.step (γ : E × Bool) (x : G.Cover v₀) : G.Cover v₀ :=
  if h : G.src γ = G.endpt v₀ x.1 then ⟨stepList γ x.1, isWalk_stepList x.2 h⟩ else x

theorem Cover.step_val {γ : E × Bool} {x : G.Cover v₀} (h : G.src γ = G.endpt v₀ x.1) : (x.step γ).1 = stepList γ x.1 := by
  rw [Cover.step, dite_eq_left h]

theorem Cover.step_spec {γ : E × Bool} {x : G.Cover v₀} (h : G.src γ = G.endpt v₀ x.1) :
    G.src (rev γ) = G.endpt v₀ (x.step γ).1 ∧ (x.step γ).step (rev γ) = x := by
  have h1 : G.src (rev γ) = G.endpt v₀ (stepList γ x.1) ∧ stepList (rev γ) (stepList γ x.1) = x.1 := by
    obtain ⟨x, hx⟩ := x
    by_cases h2 : x.head? = some (rev γ)
    · obtain ⟨y, rfl⟩ : ∃ y, x = rev γ :: y := by cases x <;> simp_all
      have h3 : stepList γ (rev γ :: y) = y := by simp [stepList]
      simp only [h3]
      exact ⟨hx.2.1, stepList_ne hx.2.2⟩
    · simp only [stepList_ne h2]
      exact ⟨G.src_rev γ, stepList_rev γ x⟩
  have h2 : G.src (rev γ) = G.endpt v₀ (x.step γ).1 := by rw [Cover.step_val h]; exact h1.1
  exact ⟨h2, Subtype.ext (by rw [Cover.step_val h2, Cover.step_val h]; exact h1.2)⟩

theorem Cover.step_inj (γ : E × Bool) (x y : G.Cover v₀) (hx : G.src γ = G.endpt v₀ x.1) (hy : G.src γ = G.endpt v₀ y.1)
    (h : x.step γ = y.step γ) : x = y := by
  rw [← (Cover.step_spec hx).2, h, (Cover.step_spec hy).2]

variable (G) (v₀)

/-- The transport along the dart `γ`. -/
noncomputable def dartOp (γ : E × Bool) : L2 (G.Cover v₀) →L[ℂ] L2 (G.Cover v₀) :=
  pullOp (fun x => G.src γ = G.endpt v₀ x.1) (Cover.step γ) (Cover.step_inj γ)

theorem star_dartOp (γ : E × Bool) : star (G.dartOp v₀ γ) = G.dartOp v₀ (rev γ) :=
  star_pullOp _ _ (fun _ h => Cover.step_spec h) fun x h => by
    have := Cover.step_spec h
    rwa [rev_rev] at this

/-- The projection onto the functions that live on the lifts of `v`. -/
noncomputable def fibreOp (v : V) : L2 (G.Cover v₀) →L[ℂ] L2 (G.Cover v₀) := pullOp (fun x => G.endpt v₀ x.1 = v) id fun _ _ _ _ h => h

omit [DecidableEq E] in
theorem star_fibreOp (v : V) : star (G.fibreOp v₀ v) = G.fibreOp v₀ v := star_pullOp _ _ (fun _ h => ⟨h, rfl⟩) fun _ h => ⟨h, rfl⟩

variable [Fintype V] [Fintype E]

/-- The periodic Jacobi operator with potential `b` and weights `a` on the universal cover. -/
noncomputable def jacobi (b : V → ℝ) (a : E → ℝ) : L2 (G.Cover v₀) →L[ℂ] L2 (G.Cover v₀) :=
  ∑ v, (b v : ℂ) • G.fibreOp v₀ v + ∑ γ : E × Bool, (a γ.1 : ℂ) • G.dartOp v₀ γ

theorem jacobi_apply (b : V → ℝ) (a : E → ℝ) (ψ : L2 (G.Cover v₀)) (x : G.Cover v₀) :
    G.jacobi v₀ b a ψ x = b (G.endpt v₀ x.1) * ψ x + ∑ γ with G.src γ = G.endpt v₀ x.1, (a γ.1 : ℂ) * ψ (x.step γ) := by
  have h1 : (∑ v, (b v : ℂ) • G.fibreOp v₀ v) ψ x = b (G.endpt v₀ x.1) * ψ x := by
    rw [_root_.sum_apply, L2.sum_apply, Finset.sum_eq_single (G.endpt v₀ x.1)]
    · change (b _ : ℂ) * (if G.endpt v₀ x.1 = G.endpt v₀ x.1 then ψ x else 0) = _
      rw [ite_eq_left rfl]
    · intro v _ hv
      change (b v : ℂ) * (if G.endpt v₀ x.1 = v then ψ x else 0) = _
      rw [ite_eq_right hv.symm, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h2 : (∑ γ : E × Bool, (a γ.1 : ℂ) • G.dartOp v₀ γ) ψ x = ∑ γ with G.src γ = G.endpt v₀ x.1, (a γ.1 : ℂ) * ψ (x.step γ) := by
    rw [_root_.sum_apply, L2.sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun γ _ => ?_
    change (a γ.1 : ℂ) * (if G.src γ = G.endpt v₀ x.1 then ψ (x.step γ) else 0) = _
    rw [mul_ite, mul_zero]
  rw [jacobi, _root_.add_apply, ← h1, ← h2]; rfl

theorem jacobi_isSelfAdjoint (b : V → ℝ) (a : E → ℝ) : IsSelfAdjoint (G.jacobi v₀ b a) := by
  exact isSelfAdjoint_combination _ _ (G.star_fibreOp v₀) (fun γ : E × Bool => a γ.1) _ ⟨rev, rev, rev_rev, rev_rev⟩ (G.star_dartOp v₀) fun _ => rfl

/-- The function that is one at the base point and zero elsewhere. -/
noncomputable def rootVec : L2 (G.Cover v₀) := lp.single 2 Cover.root 1

/-- The integral of the continuous function `f` against the density of states: the average over the vertices `v` of `G` of the integrals against
the spectral measure of the operator at the delta function of a lift of `v`. -/
noncomputable def dos (b : V → ℝ) (a : E → ℝ) (f : ℝ → ℝ) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ v, specInt (G.jacobi v b a) (G.rootVec v) f

/-- The matrix elements of the powers are the moments on the tree. -/
theorem jacobi_pow_apply (b : V → ℝ) (a : E → ℝ) (k : ℕ) (x : G.Cover v₀) :
    ((G.jacobi v₀ b a) ^ k) (G.rootVec v₀) x = (G.act v₀ (fun v => (b v : ℂ)) fun γ => (a γ.1 : ℂ))^[k] delta x.1 := by
  induction k generalizing x with
  | zero =>
    obtain ⟨x, hx⟩ := x
    rw [pow_zero, Function.iterate_zero_apply]
    change (lp.single 2 Cover.root 1 : L2 (G.Cover v₀)) ⟨x, hx⟩ = _
    rw [lp.single_apply]
    cases x with
    | nil => simp [Cover.root, delta]
    | cons γ x => rw [Pi.single_apply, ite_eq_right fun h => List.cons_ne_nil _ _ (congrArg Subtype.val h)]; rfl
  | succ k ih =>
    rw [pow_succ', Function.iterate_succ_apply']
    change G.jacobi v₀ b a (((G.jacobi v₀ b a) ^ k) (G.rootVec v₀)) x = _
    rw [jacobi_apply, act, ih]
    congr 1
    refine sum_congr rfl fun γ hγ => ?_
    rw [ih, Cover.step_val (mem_filter.1 hγ).2]

/-- The moments of the density of states. -/
theorem dos_pow (b : V → ℝ) (a : E → ℝ) (k : ℕ) :
    G.dos b a (fun x => x ^ k) = (Fintype.card V : ℝ)⁻¹ * ∑ v, G.walkMoment v b (fun γ => a γ.1) k := by
  rw [dos]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [specInt_pow (G.jacobi_isSelfAdjoint v b a), rootVec, lp.inner_single_left, ← rootVec, jacobi_pow_apply]
  have := map_walkMoment (G := G) Complex.ofRealHom v b (fun γ => a γ.1) k
  change RCLike.re ⟪(1 : ℂ), G.walkMoment v (fun v => (b v : ℂ)) (fun γ => (a γ.1 : ℂ)) k⟫_ℂ = _
  rw [show G.walkMoment v (fun v => (b v : ℂ)) (fun γ => (a γ.1 : ℂ)) k = ((G.walkMoment v b (fun γ => a γ.1) k : ℝ) : ℂ) from this.symm]
  simp

end Multigraph

end IsoDos
