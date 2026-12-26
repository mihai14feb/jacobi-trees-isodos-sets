import IsoDos.Deriv
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Finiteness of the generic fibre of the moment map
-/

open Finset

namespace IsoDos.Multigraph

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Multigraph V E)

local notation "𝓡" => MvPolynomial (V ⊕ E) ℝ

/-- An extension without nonzero derivations is algebraic. -/
theorem isAlgebraic_of_derivation {K : Type*} [Field K] [Algebra ℝ K] [Algebra.EssFiniteType ℝ K] (S : Set K)
    (h : ∀ D : Derivation ℝ K K, (∀ s ∈ S, D s = 0) → ∀ x, D x = 0) : Algebra.IsAlgebraic (IntermediateField.adjoin ℝ S) K := by
  let L := IntermediateField.adjoin ℝ S
  have h1 : Subsingleton (KaehlerDifferential L K) := by
    refine subsingleton_of_forall_eq 0 fun ω => (Module.forall_dual_apply_eq_zero_iff K ω).1 fun φ => ?_
    let D : Derivation L K K := KaehlerDifferential.linearMapEquivDerivation L K φ
    have hD : D = 0 := Derivation.ext fun x => h (D.restrictScalars ℝ) (fun s hs =>
      D.map_algebraMap (⟨s, IntermediateField.subset_adjoin ℝ S hs⟩ : L)) x
    have : φ = 0 := (KaehlerDifferential.linearMapEquivDerivation L K).injective (by rw [map_zero]; exact hD)
    rw [this, LinearMap.zero_apply]
  have h2 : Algebra.FormallyUnramified L K := ⟨h1⟩
  have h3 : Algebra.EssFiniteType L K := Algebra.EssFiniteType.of_comp ℝ L K
  have h4 : Algebra.IsSeparable L K := Algebra.FormallyUnramified.isSeparable L K
  infer_instance

open IntermediateField.algebraAdjoinAdjoin in
/-- Every variable is a root of a polynomial whose coefficients are polynomials in the moments. -/
theorem exists_poly (hG : G.Connected) (hq : Fintype.card V + 1 ≤ Fintype.card E) (P : 𝓡) :
    ∃ p : Polynomial (Algebra.adjoin ℝ (Set.range G.mom)), p ≠ 0 ∧ Polynomial.aeval P p = 0 := by
  let K := FractionRing 𝓡
  let φ : 𝓡 →ₐ[ℝ] K := IsScalarTower.toAlgHom ℝ 𝓡 K
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  have : Algebra.EssFiniteType 𝓡 K := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors 𝓡)
  have : Algebra.EssFiniteType ℝ K := Algebra.EssFiniteType.comp ℝ 𝓡 K
  let S : Set K := φ '' Set.range G.mom
  have h1 := isAlgebraic_of_derivation (K := K) S fun D hD => G.derivation_eq_zero hG hq D fun k => hD _ ⟨_, ⟨k, rfl⟩, rfl⟩
  have h2 : IsAlgebraic (Algebra.adjoin ℝ S) (φ P) :=
    (IsFractionRing.isAlgebraic_iff (Algebra.adjoin ℝ S) (IntermediateField.adjoin ℝ S) K).2 (h1.isAlgebraic _)
  obtain ⟨p, hp0, hp⟩ := h2
  let A := Algebra.adjoin ℝ (Set.range G.mom)
  let e : A ≃ₐ[ℝ] Algebra.adjoin ℝ S := (A.equivMapOfInjective φ hφ).trans (Subalgebra.equivOfEq _ _ (AlgHom.map_adjoin φ _))
  have he : ∀ a : A, ((e a : Algebra.adjoin ℝ S) : K) = φ a := fun a => rfl
  refine ⟨p.map (e.symm : Algebra.adjoin ℝ S →+* A), (Polynomial.map_ne_zero_iff e.symm.injective).2 hp0, hφ ?_⟩
  rw [map_zero, ← hp, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  refine RingHom.ext fun a => ?_
  obtain ⟨a, rfl⟩ := e.surjective a
  change φ ((e.symm (e a) : A) : 𝓡) = ((e a : Algebra.adjoin ℝ S) : K)
  rw [e.symm_apply_apply, he]

/-- **Finiteness.** Outside the zero set of a nonzero polynomial, only finitely many parameters have the same moments. -/
theorem finite_fibre (hG : G.Connected) (hq : Fintype.card V + 1 ≤ Fintype.card E) :
    ∃ P : 𝓡, P ≠ 0 ∧ ∀ θ : V ⊕ E → ℝ, MvPolynomial.eval θ P ≠ 0 →
      {θ' : V ⊕ E → ℝ | ∀ k, MvPolynomial.eval θ' (G.mom k) = MvPolynomial.eval θ (G.mom k)}.Finite := by
  let A := Algebra.adjoin ℝ (Set.range G.mom)
  choose p hp0 hp using fun i : V ⊕ E => G.exists_poly hG hq (MvPolynomial.X i)
  refine ⟨∏ i, ((p i).leadingCoeff : 𝓡), prod_ne_zero_iff.2 fun i _ h => hp0 i (Polynomial.leadingCoeff_eq_zero.1 (Subtype.ext h)), fun θ hθ => ?_⟩
  let ev : (V ⊕ E → ℝ) → A →+* ℝ := fun θ => (MvPolynomial.eval θ).comp A.val.toRingHom
  have h1 : ∀ i, (p i).map (ev θ) ≠ 0 := fun i h => by
    rw [map_prod, prod_ne_zero_iff] at hθ
    refine hθ i (mem_univ _) ?_
    have := congrArg (Polynomial.coeff · (p i).natDegree) h
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
    exact this
  refine (Set.Finite.pi (t := fun i => {t : ℝ | ((p i).map (ev θ)).IsRoot t}) fun i => ?_).subset fun θ' hθ' i _ => ?_
  · refine ((p i).map (ev θ)).roots.toFinset.finite_toSet.subset fun t ht => ?_
    simpa [h1 i] using ht
  · have h2 : ev θ' = ev θ := RingHom.ext fun ⟨a, ha⟩ => by
      change MvPolynomial.eval θ' a = MvPolynomial.eval θ a
      induction ha using Algebra.adjoin_induction with
      | mem x hx => obtain ⟨k, rfl⟩ := hx; exact hθ' k
      | algebraMap r => simp [MvPolynomial.algebraMap_eq]
      | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
      | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
    have h3 := congrArg (MvPolynomial.eval θ') (hp i)
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero, MvPolynomial.eval_X] at h3
    change Polynomial.eval (θ' i) ((p i).map (ev θ)) = 0
    rw [← h2, Polynomial.eval_map]
    exact h3

end IsoDos.Multigraph
