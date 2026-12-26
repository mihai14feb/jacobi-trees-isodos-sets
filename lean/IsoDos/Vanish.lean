import IsoDos.Relation
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.FieldSimp

/-!
# From the relation between power series to an identity at real points
-/

open Finset

namespace IsoDos

section algInd

variable {ι : Type*} {F : Type*} [Field F] [Algebra ℝ F]

theorem algInd_option [Algebra (MvPolynomial ι ℝ) F] [IsScalarTower ℝ (MvPolynomial ι ℝ) F] {z : F} (h : Transcendental (MvPolynomial ι ℝ) z) :
    AlgebraicIndependent ℝ fun o : Option ι => o.elim z fun i => algebraMap (MvPolynomial ι ℝ) F (MvPolynomial.X i) := by
  rw [algebraicIndependent_iff_injective_aeval]
  have h1 : MvPolynomial.aeval (R := ℝ) (fun o : Option ι => o.elim z fun i => algebraMap (MvPolynomial ι ℝ) F (MvPolynomial.X i)) =
      ((Polynomial.aeval z : Polynomial (MvPolynomial ι ℝ) →ₐ[MvPolynomial ι ℝ] F).restrictScalars ℝ).comp (MvPolynomial.optionEquivLeft ℝ ι).toAlgHom :=
    MvPolynomial.algHom_ext fun o => by
      cases o with
      | none => simp
      | some i => simp
  rw [h1]
  exact (transcendental_iff_injective.1 h).comp (MvPolynomial.optionEquivLeft ℝ ι).injective

/-- A finite family that generates an algebraically independent family of the same size is algebraically independent. -/
theorem algInd_of_generates {κ : Type*} [Finite κ] {p q : κ → F} (hq : AlgebraicIndependent ℝ q) (h : ∀ i, q i ∈ Algebra.adjoin ℝ (Set.range p)) :
    AlgebraicIndependent ℝ p := by
  let x : κ → Algebra.adjoin ℝ (Set.range p) := fun i => ⟨p i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let q' : κ → Algebra.adjoin ℝ (Set.range p) := fun i => ⟨q i, h i⟩
  have hx : Algebra.adjoin ℝ (Set.range x) = ⊤ := by
    rw [← Algebra.adjoin_adjoin_coe_preimage]
    congr 1
    ext y
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, hi⟩; exact ⟨i, Subtype.ext hi⟩
  have hq' : AlgebraicIndependent ℝ q' := AlgebraicIndependent.of_comp (Algebra.adjoin ℝ (Set.range p)).val hq
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℝ (Set.range x)) (Algebra.adjoin ℝ (Set.range p)) :=
    ⟨fun a => isAlgebraic_algebraMap (⟨a, by rw [hx]; trivial⟩ : Algebra.adjoin ℝ (Set.range x))⟩
  have := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite ℝ x hq'.lift_cardinalMk_le_trdeg
  exact this.1.map' (f := (Algebra.adjoin ℝ (Set.range p)).val) Subtype.val_injective

end algInd

namespace Multigraph

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] (G : Multigraph V E)

open MvPolynomial

/-- The parameters as polynomials in `z`, `U` and `f`. -/
noncomputable def par {S : Type*} [CommRing S] (r : Option (V ⊕ E) → S) : V ⊕ E → S :=
  Sum.elim (fun v => r none - (1 + G.star (fun e => r (some (.inr e))) v) * r (some (.inl v)))
    fun e => r (some (.inr e)) * (1 + r (some (.inr e))) * r (some (.inl (G.fst e))) * r (some (.inl (G.snd e)))

omit [Fintype V] in
theorem aeval_par {S : Type*} [CommRing S] [Algebra ℝ S] (r : Option (V ⊕ E) → S) (P : MvPolynomial (V ⊕ E) ℝ) :
    aeval r (aeval (G.par (X : _ → MvPolynomial (Option (V ⊕ E)) ℝ)) P) = aeval (G.par r) P := by
  have h1 : (aeval r).comp (aeval (R := ℝ) (G.par (X : _ → MvPolynomial (Option (V ⊕ E)) ℝ))) = aeval (G.par r) := algHom_ext fun i => by
    cases i with
    | inl v =>
      simp only [AlgHom.comp_apply, aeval_X, par, Sum.elim_inl, map_sub, map_mul, map_add, map_one]
      rw [G.map_star (aeval r) (map_zero _) (map_add _)]
      simp only [aeval_X]
    | inr e => simp [par]
  rw [← h1]; rfl

/-- The polynomial that expresses the relation. -/
noncomputable def relPoly (B : V → MvPolynomial (V ⊕ E) ℝ) (Γ : E → MvPolynomial (V ⊕ E) ℝ) : MvPolynomial (Option (V ⊕ E)) ℝ :=
  ∑ v, aeval (G.par X) (B v) * ∏ u ∈ univ.erase v, X (some (.inl u)) + (∑ e, aeval (G.par X) (Γ e) * X (some (.inr e))) * ∏ u, X (some (.inl u))

theorem aeval_relPoly {F : Type*} [Field F] [Algebra ℝ F] (B : V → MvPolynomial (V ⊕ E) ℝ) (Γ : E → MvPolynomial (V ⊕ E) ℝ) (r : Option (V ⊕ E) → F)
    (hr : ∀ v, r (some (.inl v)) ≠ 0) : aeval r (G.relPoly B Γ) =
      (∏ u, r (some (.inl u))) * (∑ v, aeval (G.par r) (B v) * (r (some (.inl v)))⁻¹ + ∑ e, aeval (G.par r) (Γ e) * r (some (.inr e))) := by
  simp only [relPoly, map_add, map_sum, map_mul, map_prod, aeval_X, aeval_par, mul_add, mul_sum]
  congr 1
  · refine sum_congr rfl fun v _ => ?_
    rw [← Finset.mul_prod_erase univ (fun u => r (some (.inl u))) (mem_univ v)]
    have := hr v
    field_simp
  · rw [sum_mul]; exact sum_congr rfl fun e _ => by ring

/-- **The identity at real points**, for a field that contains generic parameters. -/
theorem real_identity_aux {F : Type*} [Field F] [Algebra ℝ F] {q r : Option (V ⊕ E) → F} (hq : AlgebraicIndependent ℝ q) (hr : ∀ v, r (some (.inl v)) ≠ 0)
    (h0 : r none = q none) (h1 : ∀ i, G.par r i = q (some i)) (B : V → MvPolynomial (V ⊕ E) ℝ) (Γ : E → MvPolynomial (V ⊕ E) ℝ)
    (h : ∑ v, aeval (G.par r) (B v) * (r (some (.inl v)))⁻¹ + ∑ e, aeval (G.par r) (Γ e) * r (some (.inr e)) = 0)
    (z : ℝ) (x : V → ℝ) (y : E → ℝ) (hx : ∀ v, x v ≠ 0) :
    let θ : V ⊕ E → ℝ := Sum.elim (fun v => z - G.star y v / x v) fun e => y e ^ 2 / (x (G.fst e) * x (G.snd e))
    ∑ v, eval θ (B v) * x v + ∑ e, eval θ (Γ e) * y e = 0 := by
  have hmem : ∀ o, r o ∈ Algebra.adjoin ℝ (Set.range r) := fun o => Algebra.subset_adjoin ⟨o, rfl⟩
  have hp : AlgebraicIndependent ℝ r := algInd_of_generates hq fun o => by
    cases o with
    | none => rw [← h0]; exact hmem _
    | some i =>
      rw [← h1]
      cases i with
      | inl v =>
        refine sub_mem (hmem _) (mul_mem (add_mem (one_mem _) (sum_mem fun e _ => add_mem ?_ ?_)) (hmem _)) <;> split_ifs
        · exact hmem _
        · exact zero_mem _
        · exact hmem _
        · exact zero_mem _
      | inr e => exact mul_mem (mul_mem (mul_mem (hmem _) (add_mem (one_mem _) (hmem _))) (hmem _)) (hmem _)
  have hΘ : G.relPoly B Γ = 0 := by
    refine hp.eq_zero_of_aeval_eq_zero _ ?_
    rw [aeval_relPoly G B Γ r hr, h, mul_zero]
  let θ : ℝ → V ⊕ E → ℝ := fun s => Sum.elim (fun v => z - (s + G.star y v) / x v) fun e => y e * (s + y e) / (x (G.fst e) * x (G.snd e))
  let Ψ : ℝ → ℝ := fun s => ∑ v, eval (θ s) (B v) * x v + ∑ e, eval (θ s) (Γ e) * y e
  have hθ : Continuous θ := continuous_pi fun i => by
    cases i with
    | inl v => simp only [θ, Sum.elim_inl]; fun_prop
    | inr e => simp only [θ, Sum.elim_inr]; fun_prop
  have hΨ : Continuous Ψ := by
    refine (continuous_finsetSum _ fun v _ => ?_).add (continuous_finsetSum _ fun e _ => ?_)
    · exact ((MvPolynomial.continuous_eval _).comp hθ).mul continuous_const
    · exact ((MvPolynomial.continuous_eval _).comp hθ).mul continuous_const
  have h2 : ∀ s, s ≠ 0 → Ψ s = 0 := fun s hs => by
    let ρ : Option (V ⊕ E) → ℝ := fun o => o.elim z (Sum.elim (fun v => s / x v) fun e => y e / s)
    have hρ : ∀ v, ρ (some (.inl v)) ≠ 0 := fun v => div_ne_zero hs (hx v)
    have h3 : G.par ρ = θ s := funext fun i => by
      cases i with
      | inl v =>
        have h4 : G.star (fun e => y e / s) v = G.star y v / s := (G.map_star (fun t => t / s) (zero_div _) (fun _ _ => add_div _ _ _) y v).symm
        change z - (1 + G.star (fun e => y e / s) v) * (s / x v) = z - (s + G.star y v) / x v
        have := hx v
        rw [h4]; field_simp
      | inr e =>
        have := hx (G.fst e)
        have := hx (G.snd e)
        change y e / s * (1 + y e / s) * (s / x (G.fst e)) * (s / x (G.snd e)) = y e * (s + y e) / (x (G.fst e) * x (G.snd e))
        field_simp
    have h4 := aeval_relPoly G B Γ ρ hρ
    rw [hΘ, map_zero, h3] at h4
    have h5 := (mul_eq_zero.1 h4.symm).resolve_left (prod_ne_zero_iff.2 fun v _ => hρ v)
    have h6 : Ψ s = s * (∑ v, aeval (θ s) (B v) * (ρ (some (.inl v)))⁻¹ + ∑ e, aeval (θ s) (Γ e) * ρ (some (.inr e))) := by
      simp only [Ψ, mul_add, mul_sum]
      congr 1
      · refine sum_congr rfl fun v _ => ?_
        have := hx v
        change _ = s * (eval (θ s) (B v) * (s / x v)⁻¹)
        field_simp
      · refine sum_congr rfl fun e _ => ?_
        change _ = s * (eval (θ s) (Γ e) * (y e / s))
        field_simp
    rw [h6, h5, mul_zero]
  have h3 : Ψ 0 = 0 := congrFun (Continuous.ext_on (dense_compl_singleton 0) hΨ continuous_const (g := fun _ => 0) fun s hs => h2 s hs) 0
  have h4 : θ 0 = Sum.elim (fun v => z - G.star y v / x v) fun e => y e ^ 2 / (x (G.fst e) * x (G.snd e)) := by
    simp only [θ, zero_add, sq]
  intro θ'
  rw [show θ' = θ 0 from h4.symm]
  exact h3

end Multigraph

end IsoDos
