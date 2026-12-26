import IsoDos.Dimension
import IsoDos.Sphere
import IsoDos.Regroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The generic dimension of the IsoDOS set, for all connected graphs

`generic_dimension` collects the three cases. A connected graph with `p` vertices has at least `p - 1` edges.

* no cycle: dimension `p - 1`;
* one cycle of length `ℓ`: dimension `ℓ - 1`;
* at least two independent cycles: dimension `0`, and the IsoDOS set is finite.

`generic_not_torus`: for a graph with at least two independent cycles, the IsoDOS set of a generic parameter is not a torus of positive dimension.
-/

open Finset Module
open scoped ContDiff

namespace IsoDos

/-- A finite set is a submanifold of dimension zero near each of its points. -/
theorem isSubmanifoldAt_of_finite {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {S : Set W} (hS : S.Finite) {θ : W}
    (hθ : θ ∈ S) : IsSubmanifoldAt S θ 0 := by
  let e : W ≃L[ℝ] (Fin (finrank ℝ W) → ℝ) := (finBasis ℝ W).equivFunL
  refine isSubmanifoldAt_of_fibre (Φ := e) (D := (e : W →L[ℝ] (Fin (finrank ℝ W) → ℝ))) e.contDiff e.hasFDerivAt ?_ (by simp) (U := (S \ {θ})ᶜ)
    (hS.subset Set.diff_subset).isClosed.isOpen_compl (fun h => h.2 rfl) fun θ' hθ' => ?_
  · have h1 : LinearMap.ker ((e : W →L[ℝ] (Fin (finrank ℝ W) → ℝ)) : W →ₗ[ℝ] Fin (finrank ℝ W) → ℝ) = ⊥ := LinearMap.ker_eq_bot.2 e.injective
    rw [h1, finrank_bot]
  · rw [e.injective.eq_iff]
    refine ⟨fun h => ?_, fun h => h ▸ hθ⟩
    by_contra h1
    exact hθ' ⟨h, h1⟩

namespace Multigraph

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] {G : Multigraph V E}

theorem Connected.card_le [Nonempty V] (hG : G.Connected) : Fintype.card V ≤ Fintype.card E + 1 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  rw [← finrank_cob hG v₀]
  have h1 := Submodule.finrank_le (LinearMap.range G.cob)
  rw [Module.finrank_fintype_fun_eq_card] at h1
  omega

/-- The dimension of the IsoDOS set at a generic parameter. -/
noncomputable def isoDosDim (G : Multigraph V E) : ℕ :=
  if Fintype.card V = Fintype.card E + 1 then Fintype.card V - 1 else if Fintype.card E = Fintype.card V then G.cycleLength - 1 else 0

/-- **The generic dimension of the IsoDOS set.** For every finite connected graph there is a nonzero polynomial such that the IsoDOS set is a smooth
submanifold of dimension `isoDosDim G` near every parameter with positive weights where the polynomial does not vanish. -/
theorem generic_dimension [Nonempty V] (hG : G.Connected) :
    ∃ P : MvPolynomial (V ⊕ E) ℝ, P ≠ 0 ∧ ∀ θ : (V → ℝ) × (E → ℝ), (∀ e, 0 < θ.2 e) → MvPolynomial.eval (Sum.elim θ.1 θ.2) P ≠ 0 →
      IsSubmanifoldAt (G.isoDos θ) θ G.isoDosDim := by
  have h0 := hG.card_le
  by_cases h1 : Fintype.card V = Fintype.card E + 1
  · rw [isoDosDim, ite_eq_left h1]; exact tree_dimension hG h1
  by_cases h2 : Fintype.card E = Fintype.card V
  · rw [isoDosDim, ite_eq_right h1, ite_eq_left h2]; exact cycle_dimension hG h2
  rw [isoDosDim, ite_eq_right h1, ite_eq_right h2]
  obtain ⟨P, hP0, hP⟩ := G.finite_isoDos hG (by omega)
  exact ⟨P, hP0, fun θ hθ hPθ => isSubmanifoldAt_of_finite (hP θ hPθ) ⟨hθ, fun _ _ => rfl⟩⟩

/-- **Not a torus.** For a finite connected graph with at least two independent cycles, the IsoDOS set is not homeomorphic to a torus of positive
dimension, for all parameters in an open and dense set. -/
theorem generic_not_torus (hG : G.Connected) (hq : Fintype.card V + 1 ≤ Fintype.card E) :
    ∃ U : Set ((V → ℝ) × (E → ℝ)), IsOpen U ∧ Dense U ∧ ∀ θ ∈ U, ∀ d : ℕ, 0 < d → IsEmpty (G.isoDos θ ≃ₜ (Fin d → Circle)) := by
  obtain ⟨U, h1, h2, h3⟩ := G.generic_isoDos hG hq
  refine ⟨U, h1, h2, fun θ hθ d hd => ⟨fun e => ?_⟩⟩
  have : Finite (G.isoDos θ) := (h3 θ hθ).to_subtype
  have h4 : Finite (Fin d → Circle) := Finite.of_equiv _ e.toEquiv
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Infinite (Set.Ioc (-Real.pi) Real.pi) := (Set.Ioc_infinite (by linarith [Real.pi_pos])).to_subtype
  have : Infinite Circle := Infinite.of_surjective _ Circle.argEquiv.surjective
  exact not_finite (Fin d → Circle)

end Multigraph

end IsoDos
