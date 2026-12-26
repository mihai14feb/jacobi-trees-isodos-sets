import IsoDos.Dimension
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Basic.Finite.Prod

/-!
# Other graphs with the same density of states

The parameters of a second graph `G'` with `card V' + card E' ≤ card V + card E` that have the same density of states as a generic parameter
of `G` form a finite set. So the finiteness also holds for all periodic Jacobi operators with the same numbers of vertices and edges in the
quotient, not only for those on the graph `G`.

* `finite_isoDos_other`: one second graph.
* `finite_isoDos_all`: all graphs with the same numbers of vertices and edges at the same time; `generic_isoDos_all` is the version with an open
  and dense set.
-/

open Finset

namespace IsoDos

/-- If the ring of polynomials in `σ` is algebraic over the polynomials `m k`, and `τ` has at most as many elements as `σ`, then for generic
`θ` the system `m' k (θ') = m k (θ)` has finitely many solutions. -/
theorem finite_system {σ τ : Type*} [Fintype σ] [Fintype τ] (m : ℕ → MvPolynomial σ ℝ) (m' : ℕ → MvPolynomial τ ℝ)
    (h : Algebra.IsAlgebraic (Algebra.adjoin ℝ (Set.range m)) (MvPolynomial σ ℝ)) (hc : Fintype.card τ ≤ Fintype.card σ) :
    ∃ P : MvPolynomial σ ℝ, P ≠ 0 ∧ ∀ θ : σ → ℝ, MvPolynomial.eval θ P ≠ 0 →
      {θ' : τ → ℝ | ∀ k, MvPolynomial.eval θ' (m' k) = MvPolynomial.eval θ (m k)}.Finite := by
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_subset (R := ℝ) (Set.range m)
  have h1 : Cardinal.mk t = Fintype.card σ := by
    rw [hb.cardinalMk_eq_trdeg, MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype, Cardinal.lift_natCast]
  obtain ⟨e⟩ : Nonempty (Fin (Fintype.card σ) ≃ t) := by
    have hf : Finite t := Cardinal.mk_lt_aleph0_iff.1 (h1 ▸ Cardinal.natCast_lt_aleph0)
    have := Fintype.ofFinite t
    rw [Cardinal.mk_fintype, Nat.cast_inj] at h1
    exact ⟨(Fintype.equivFinOfCardEq h1).symm⟩
  choose k hk using fun i => ht (e i).2
  have hx : AlgebraicIndependent ℝ fun i => m (k i) := by
    have : (fun i => m (k i)) = (fun x : t => (x : MvPolynomial σ ℝ)) ∘ e := funext hk
    rw [this]; exact hb.1.comp e e.injective
  have key : ∀ (Q : MvPolynomial (Fin (Fintype.card σ)) ℝ) (θ : σ → ℝ) (θ' : τ → ℝ),
      (∀ k, MvPolynomial.eval θ' (m' k) = MvPolynomial.eval θ (m k)) →
      MvPolynomial.eval θ' (MvPolynomial.aeval (fun i => m' (k i)) Q) = MvPolynomial.eval θ (MvPolynomial.aeval (fun i => m (k i)) Q) := by
    intro Q θ θ' hθ
    induction Q using MvPolynomial.induction_on with
    | C r => simp [MvPolynomial.algebraMap_eq]
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hθ]
  by_cases hi : AlgebraicIndependent ℝ fun i => m' (k i)
  · have hb' : IsTranscendenceBasis ℝ fun i => m' (k i) := by
      refine hi.isTranscendenceBasis_of_lift_trdeg_le_of_finite ?_
      rw [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype, Cardinal.mk_fintype]
      simpa using hc
    have ha := hb'.isAlgebraic
    choose p hp0 hp using fun i : τ => ha.isAlgebraic (MvPolynomial.X i)
    have hQ : ∀ i, ∃ Q : MvPolynomial (Fin (Fintype.card σ)) ℝ, MvPolynomial.aeval (fun i => m' (k i)) Q = ((p i).leadingCoeff : MvPolynomial τ ℝ) := by
      intro i
      exact (Algebra.adjoin_range_eq_range_aeval ℝ fun i => m' (k i)).le (p i).leadingCoeff.2
    choose Q hQ using hQ
    refine ⟨MvPolynomial.aeval (fun i => m (k i)) (∏ i, Q i), fun h0 => ?_, fun θ hθ => ?_⟩
    · obtain ⟨i, -, hi0⟩ := prod_eq_zero_iff.1 (hx (h0.trans (map_zero _).symm))
      refine hp0 i (Polynomial.leadingCoeff_eq_zero.1 (Subtype.ext ?_))
      rw [← hQ, hi0, map_zero]; rfl
    rcases Set.eq_empty_or_nonempty {θ' : τ → ℝ | ∀ k, MvPolynomial.eval θ' (m' k) = MvPolynomial.eval θ (m k)} with h0 | ⟨θ₀, h₀⟩
    · rw [h0]; exact Set.finite_empty
    let A := Algebra.adjoin ℝ (Set.range fun i => m' (k i))
    let ev : (τ → ℝ) → A →+* ℝ := fun θ => (MvPolynomial.eval θ).comp A.val.toRingHom
    have h2 : ∀ i, (p i).map (ev θ₀) ≠ 0 := fun i h => by
      rw [← key _ θ θ₀ h₀, map_prod, map_prod, prod_ne_zero_iff] at hθ
      refine hθ i (mem_univ _) ?_
      rw [hQ]
      have := congrArg (Polynomial.coeff · (p i).natDegree) h
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
      exact this
    refine (Set.Finite.pi (t := fun i => {t : ℝ | ((p i).map (ev θ₀)).IsRoot t}) fun i => ?_).subset fun θ' hθ' i _ => ?_
    · refine ((p i).map (ev θ₀)).roots.toFinset.finite_toSet.subset fun t ht => ?_
      simpa [h2 i] using ht
    · have h3 : ev θ' = ev θ₀ := RingHom.ext fun ⟨a, ha⟩ => by
        change MvPolynomial.eval θ' a = MvPolynomial.eval θ₀ a
        obtain ⟨a, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval ℝ fun i => m' (k i)).le ha
        exact (key a θ θ' hθ').trans (key a θ θ₀ h₀).symm
      have h4 := congrArg (MvPolynomial.eval θ') (hp i)
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero, MvPolynomial.eval_X] at h4
      change Polynomial.eval (θ' i) ((p i).map (ev θ₀)) = 0
      rw [← h3, Polynomial.eval_map]
      exact h4
  · rw [algebraicIndependent_iff] at hi
    push Not at hi
    obtain ⟨Q, hQ, hQ0⟩ := hi
    refine ⟨MvPolynomial.aeval (fun i => m (k i)) Q, fun h0 => hQ0 (hx (h0.trans (map_zero _).symm)), fun θ hθ => ?_⟩
    refine Set.finite_empty.subset fun θ' hθ' => hθ ?_
    rw [← key Q θ θ' hθ', hQ, map_zero]

namespace Multigraph

variable {V E V' E' : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V'] [Fintype V'] [Fintype E'] [DecidableEq E']

/-- **Finiteness for a second graph.** For generic parameters on `G`, a graph `G'` with at most as many vertices and edges in total has only
finitely many parameters with the same density of states. The graph `G'` does not have to be connected. -/
theorem finite_isoDos_other (G : Multigraph V E) (G' : Multigraph V' E') (hG : G.Connected) (hq : Fintype.card V + 1 ≤ Fintype.card E)
    (hc : Fintype.card V' + Fintype.card E' ≤ Fintype.card V + Fintype.card E) :
    ∃ P : MvPolynomial (V ⊕ E) ℝ, P ≠ 0 ∧ ∀ θ : (V → ℝ) × (E → ℝ), MvPolynomial.eval (Sum.elim θ.1 θ.2) P ≠ 0 →
      {θ' : (V' → ℝ) × (E' → ℝ) | (∀ e, 0 < θ'.2 e) ∧ ∀ f : ℝ → ℝ, Continuous f → G'.dos θ'.1 θ'.2 f = G.dos θ.1 θ.2 f}.Finite := by
  obtain ⟨P, hP0, hP⟩ := finite_system G.mom (fun k => MvPolynomial.C ((Fintype.card V : ℝ) * (Fintype.card V' : ℝ)⁻¹) * G'.mom k)
    ⟨fun P => G.exists_poly hG hq P⟩ (by simpa using hc)
  refine ⟨sqs P, fun h => hP0 (sqs_eq_zero h), fun θ hθ => ?_⟩
  rw [eval_sqs] at hθ
  obtain ⟨e⟩ := Fintype.card_pos_iff.1 (show 0 < Fintype.card E by omega)
  have hV : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos_iff.2 ⟨G.fst e⟩).ne'
  refine Set.Finite.of_injOn (f := fun θ' : (V' → ℝ) × (E' → ℝ) => (Sum.elim θ'.1 fun e => θ'.2 e ^ 2 : V' ⊕ E' → ℝ)) ?_
    (fun θ₁ h₁ θ₂ h₂ h => ?_) (hP _ hθ)
  · intro θ' hθ' k
    change MvPolynomial.eval (Sum.elim θ'.1 fun e => θ'.2 e ^ 2) _ = _
    rw [map_mul, MvPolynomial.eval_C, eval_mom, eval_mom]
    have := hθ'.2 (fun x => x ^ k) (continuous_pow k)
    rw [dos_pow, dos_pow] at this
    rw [mul_assoc, this, mul_inv_cancel_left₀ hV]
  · refine Prod.ext (funext fun v => congrFun h (.inl v)) (funext fun e => ?_)
    exact (pow_left_inj₀ (h₁.1 e).le (h₂.1 e).le two_ne_zero).1 (congrFun h (.inr e))

instance [Finite V] [Finite E] : Finite (Multigraph V E) :=
  Finite.of_injective (fun G : Multigraph V E => (G.fst, G.snd)) fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl

/-- **Finiteness for all graphs of the same size.** For generic parameters on `G` there are only finitely many pairs of a graph with the same
vertex set and edge set and parameters on it with the same density of states. -/
theorem finite_isoDos_all (G : Multigraph V E) (hG : G.Connected) (hq : Fintype.card V + 1 ≤ Fintype.card E) :
    ∃ P : MvPolynomial (V ⊕ E) ℝ, P ≠ 0 ∧ ∀ θ : (V → ℝ) × (E → ℝ), MvPolynomial.eval (Sum.elim θ.1 θ.2) P ≠ 0 →
      {x : Multigraph V E × ((V → ℝ) × (E → ℝ)) | (∀ e, 0 < x.2.2 e) ∧
        ∀ f : ℝ → ℝ, Continuous f → x.1.dos x.2.1 x.2.2 f = G.dos θ.1 θ.2 f}.Finite := by
  have := Fintype.ofFinite (Multigraph V E)
  choose P hP0 hP using fun G' : Multigraph V E => G.finite_isoDos_other G' hG hq le_rfl
  refine ⟨∏ G', P G', prod_ne_zero_iff.2 fun G' _ => hP0 G', fun θ hθ => ?_⟩
  rw [map_prod, prod_ne_zero_iff] at hθ
  refine (Set.finite_iUnion fun G' => (hP G' θ (hθ G' (mem_univ _))).image fun θ' => (G', θ')).subset fun x hx => ?_
  exact Set.mem_iUnion.2 ⟨x.1, x.2, hx, rfl⟩

/-- For all parameters in an open and dense set there are only finitely many pairs of a graph with the same vertex set and edge set and parameters
on it with the same density of states. -/
theorem generic_isoDos_all (G : Multigraph V E) (hG : G.Connected) (hq : Fintype.card V + 1 ≤ Fintype.card E) :
    ∃ U : Set ((V → ℝ) × (E → ℝ)), IsOpen U ∧ Dense U ∧ ∀ θ ∈ U,
      {x : Multigraph V E × ((V → ℝ) × (E → ℝ)) | (∀ e, 0 < x.2.2 e) ∧
        ∀ f : ℝ → ℝ, Continuous f → x.1.dos x.2.1 x.2.2 f = G.dos θ.1 θ.2 f}.Finite := by
  obtain ⟨P, hP0, hP⟩ := G.finite_isoDos_all hG hq
  exact ⟨_, (isOpen_dense_ne_zero hP0).1, (isOpen_dense_ne_zero hP0).2, fun θ hθ => hP θ hθ⟩

end Multigraph

end IsoDos
