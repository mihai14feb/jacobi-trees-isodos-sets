import IsoDos.ContractInj
import IsoDos.Series
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis

/-!
# Injectivity at one point gives injectivity at almost all points
-/

open Finset

namespace IsoDos.Multigraph

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]

theorem trace_mul_ham {S : Type*} [CommRing S] (G : Multigraph V E) (Q : Matrix V V S) (β : V → S) (α : E → S) :
    Matrix.trace (Q * G.ham β α) = ∑ v, β v * Q v v + ∑ e, α e * (Q (G.snd e) (G.fst e) + Q (G.fst e) (G.snd e)) := by
  rw [← G.sum_ham β α fun i j => Q j i]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _

/-- The coefficient of the linear form `(β, α) ↦ tr (H ^ k * H (β, α))`. -/
def cf {S : Type*} [CommRing S] (G : Multigraph V E) (σ : E → S) (b : V → S) (a : E → S) (k : ℕ) : V ⊕ E → S
  | .inl v => (G.ham b (fun e => σ e * a e) ^ k) v v
  | .inr e => σ e * ((G.ham b (fun e => σ e * a e) ^ k) (G.snd e) (G.fst e) + (G.ham b (fun e => σ e * a e) ^ k) (G.fst e) (G.snd e))

theorem trace_eq_cf (G : Multigraph V E) (b : V → ℝ) (a : E → ℝ) (s : E → Bool) (k : ℕ) (β : V → ℝ) (α : E → ℝ) :
    Matrix.trace (G.ham b (tw s a) ^ k * G.ham β (tw s α)) = ∑ i, G.cf (fun e => sg (s e)) b a k i * Sum.elim β α i := by
  rw [trace_mul_ham, Fintype.sum_sum_type]
  congr 1
  · exact sum_congr rfl fun v _ => mul_comm _ _
  · refine sum_congr rfl fun e _ => ?_
    simp only [cf, Sum.elim_inr, show tw s a = fun e => sg (s e) * a e from rfl, show tw s α e = sg (s e) * α e from rfl]
    ring

theorem map_cf {S S' : Type*} [CommRing S] [CommRing S'] (φ : S →+* S') (G : Multigraph V E) (σ : E → S) (b : V → S) (a : E → S) (k : ℕ) (i : V ⊕ E) :
    φ (G.cf σ b a k i) = G.cf (fun e => φ (σ e)) (fun v => φ (b v)) (fun e => φ (a e)) k i := by
  have h1 : ∀ u v, φ ((G.ham b (fun e => σ e * a e) ^ k) u v) = (G.ham (fun v => φ (b v)) (fun e => φ (σ e) * φ (a e)) ^ k) u v := fun u v => by
    have : (G.ham b fun e => σ e * a e).map φ = G.ham (fun v => φ (b v)) fun e => φ (σ e) * φ (a e) := by
      rw [ham_map]; simp only [map_mul]
    rw [← this, ← Matrix.map_apply (f := φ) (M := G.ham b (fun e => σ e * a e) ^ k), Matrix.map_pow]
  cases i with
  | inl v => exact h1 v v
  | inr e => simp only [cf, map_mul, map_add, h1]

open MvPolynomial

/-- Functionals without a common zero contain a basis. -/
theorem exists_basis_rows {ι I : Type*} [Fintype ι] [DecidableEq ι] (M : I → ι → ℝ) (h : ∀ u : ι → ℝ, (∀ i, ∑ j, M i j * u j = 0) → u = 0) :
    ∃ f : ι → I, (Matrix.of fun i j => M (f i) j).det ≠ 0 := by
  have hspan : Submodule.span ℝ (Set.range M) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have h1 : ∀ x : ι → ℝ, φ x = ∑ j, x j * φ (Pi.single j 1) := fun x => by
      conv_lhs => rw [← Finset.univ_sum_single x]
      rw [map_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    refine hφ0 (LinearMap.ext fun x => ?_)
    have h2 := h (fun j => φ (Pi.single j 1)) fun i => by
      rw [← h1]; exact hφ (Submodule.subset_span ⟨i, rfl⟩)
    rw [h1 x]
    simp [congrFun h2]
  obtain ⟨κ, g, -, hg, hli⟩ := exists_linearIndependent' ℝ M
  let B := Module.Basis.mk hli (by rw [hg, hspan])
  let e : ι ≃ κ := (Pi.basisFun ℝ ι).indexEquiv B
  refine ⟨fun i => g (e i), fun hdet => ?_⟩
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  have hli' : LinearIndependent ℝ fun i => M (g (e i)) := hli.comp _ e.injective
  refine hw0 (funext fun i => Fintype.linearIndependent_iff.1 hli' w ?_ i)
  funext j
  have := congrFun hw j
  simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using this

/-- **Genericity.** -/
theorem Inj.generic {G : Multigraph V E} {b₀ : V → ℝ} {a₀ : E → ℝ} (h : G.Inj b₀ a₀) :
    ∃ P : MvPolynomial (V ⊕ E) ℝ, P ≠ 0 ∧ ∀ b a, eval (Sum.elim b a) P ≠ 0 → G.Inj b a := by
  classical
  obtain ⟨f, hf⟩ := exists_basis_rows (I := (E → Bool) × ℕ) (fun i j => G.cf (fun e => sg (i.1 e)) b₀ a₀ i.2 j) fun u hu => by
    have h1 := h (fun v => u (.inl v)) (fun e => u (.inr e)) fun s k => by
      rw [trace_eq_cf, ← hu (s, k)]
      exact sum_congr rfl fun i _ => by cases i <;> rfl
    funext i
    cases i with
    | inl v => exact congrFun h1.1 v
    | inr e => exact congrFun h1.2 e
  let M : Matrix (V ⊕ E) (V ⊕ E) (MvPolynomial (V ⊕ E) ℝ) := Matrix.of fun i j =>
    G.cf (fun e => C (sg ((f i).1 e))) (fun v => X (.inl v)) (fun e => X (.inr e)) (f i).2 j
  have hM : ∀ b a, eval (Sum.elim b a) M.det = (Matrix.of fun i j => G.cf (fun e => sg ((f i).1 e)) b a (f i).2 j).det := fun b a => by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.of_apply]
    rw [map_cf]; simp
  refine ⟨M.det, fun h0 => hf ?_, fun b a hP β α hβα => ?_⟩
  · rw [← hM, h0, map_zero]
  · rw [hM] at hP
    have h1 := Matrix.eq_zero_of_mulVec_eq_zero hP (v := Sum.elim β α) (funext fun i => by
      have := hβα (f i).1 (f i).2
      rw [trace_eq_cf] at this
      exact this)
    exact ⟨funext fun v => congrFun h1 (.inl v), funext fun e => congrFun h1 (.inr e)⟩

theorem Inj.exists_pos {G : Multigraph V E} {b₀ : V → ℝ} {a₀ : E → ℝ} (h : G.Inj b₀ a₀) :
    ∃ b a, (∀ v, 0 ≤ b v) ∧ (∀ e, 0 < a e) ∧ G.Inj b a := by
  obtain ⟨P, hP, h1⟩ := h.generic
  by_contra hcon
  push Not at hcon
  refine hP (funext_set (fun _ => Set.Ioi (0 : ℝ)) (fun _ => Set.Ioi_infinite _) fun x hx => ?_)
  rw [map_zero]
  by_contra hne
  have h2 : (Sum.elim (fun v => x (.inl v)) fun e => x (.inr e)) = x := by funext s; cases s <;> rfl
  exact hcon (fun v => x (.inl v)) (fun e => x (.inr e)) (fun v => (hx (.inl v) (Set.mem_univ _)).le) (fun e => hx (.inr e) (Set.mem_univ _))
    (h1 _ _ (by rw [h2]; exact hne))

end IsoDos.Multigraph
