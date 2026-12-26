import IsoDos.Signs
import IsoDos.GraphLemma
import IsoDos.Cobound
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Order.Star.Real

/-!
# The largest eigenvalue

If the sign of one edge of the cycle is changed, then the largest eigenvalue becomes smaller. The largest eigenvalue of the matrix with positive weights
is simple.
-/

open Finset
open scoped Pointwise

namespace IsoDos.Multigraph

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] {G : Multigraph V E}

theorem quad_ham (b : V → ℝ) (a : E → ℝ) (x : V → ℝ) :
    x ⬝ᵥ (G.ham b a).mulVec x = ∑ v, b v * (x v * x v) + ∑ e, a e * (2 * (x (G.fst e) * x (G.snd e))) := by
  have h1 := G.sum_ham b a fun i j => x i * x j
  have h2 : x ⬝ᵥ (G.ham b a).mulVec x = ∑ i, ∑ j, G.ham b a i j * (x i * x j) := by
    simp only [dotProduct, Matrix.mulVec, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [h2, h1]
  congr 1
  exact sum_congr rfl fun e _ => by ring

theorem quad_sub (A : Matrix V V ℝ) (l : ℝ) (x : V → ℝ) : x ⬝ᵥ (l • (1 : Matrix V V ℝ) - A).mulVec x = l * (x ⬝ᵥ x) - x ⬝ᵥ A.mulVec x := by
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]

/-- **Perron–Frobenius.** A vector whose quadratic form for some signs reaches the largest eigenvalue of the matrix with positive weights has no zeros,
and the signs agree with the signs of the vector. -/
theorem perron_pos (hG : G.Connected) {b : V → ℝ} {a : E → ℝ} (ha : ∀ e, 0 < a e) {l : ℝ} (hl : (l • (1 : Matrix V V ℝ) - G.ham b a).PosSemidef)
    {x : V → ℝ} (hx : x ≠ 0) (s : E → Bool) (h : l * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.ham b (tw s a)).mulVec x) :
    (∀ v, x v ≠ 0) ∧ ∀ e, 0 < sg (s e) * (x (G.fst e) * x (G.snd e)) := by
  set w : V → ℝ := fun v => |x v| with hw
  have hww : w ⬝ᵥ w = x ⬝ᵥ x := sum_congr rfl fun v _ => abs_mul_abs_self _
  have hterm : ∀ e, 0 ≤ a e * (2 * (w (G.fst e) * w (G.snd e))) - tw s a e * (2 * (x (G.fst e) * x (G.snd e))) := fun e => by
    have h1 : sg (s e) * (x (G.fst e) * x (G.snd e)) ≤ w (G.fst e) * w (G.snd e) := by
      rw [hw, ← abs_mul]
      cases s e
      · simpa [sg, abs_mul] using neg_le_abs (x (G.fst e) * x (G.snd e))
      · simpa [sg] using le_abs_self (x (G.fst e) * x (G.snd e))
    have h2 := mul_le_mul_of_nonneg_left h1 (ha e).le
    rw [tw]; linarith
  have hsum : w ⬝ᵥ (G.ham b a).mulVec w - x ⬝ᵥ (G.ham b (tw s a)).mulVec x =
      ∑ e, (a e * (2 * (w (G.fst e) * w (G.snd e))) - tw s a e * (2 * (x (G.fst e) * x (G.snd e)))) := by
    rw [quad_ham, quad_ham, sum_sub_distrib]
    have : ∑ v, b v * (w v * w v) = ∑ v, b v * (x v * x v) := sum_congr rfl fun v _ => by rw [hw]; simp only [abs_mul_abs_self]
    rw [this]; ring
  have h1 : 0 ≤ w ⬝ᵥ (l • (1 : Matrix V V ℝ) - G.ham b a).mulVec w := hl.dotProduct_mulVec_nonneg w
  have h2 : 0 ≤ ∑ e, (a e * (2 * (w (G.fst e) * w (G.snd e))) - tw s a e * (2 * (x (G.fst e) * x (G.snd e)))) := sum_nonneg fun e _ => hterm e
  rw [quad_sub, hww] at h1
  have h3 : w ⬝ᵥ (l • (1 : Matrix V V ℝ) - G.ham b a).mulVec w = 0 := by rw [quad_sub, hww]; linarith
  have h4 : (l • (1 : Matrix V V ℝ) - G.ham b a).mulVec w = 0 := hl.dotProduct_mulVec_zero_iff.1 (by rw [star_trivial]; exact h3)
  have h5 : ∀ e, a e * (2 * (w (G.fst e) * w (G.snd e))) - tw s a e * (2 * (x (G.fst e) * x (G.snd e))) = 0 := fun e =>
    (sum_eq_zero_iff_of_nonneg fun e _ => hterm e).1 (by linarith) e (mem_univ e)
  have hzero : ∀ v e u, G.Joins e v u → w v = 0 → w u = 0 := fun v e u he hv => by
    have h6 := congrFun h4 v
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, hv, smul_zero, zero_sub, Pi.zero_apply, neg_eq_zero,
      ham_mulVec, hv, mul_zero, zero_add] at h6
    have h7 : ∀ e, 0 ≤ a e * ((if G.fst e = v then w (G.snd e) else 0) + if G.snd e = v then w (G.fst e) else 0) := fun e => by
      refine mul_nonneg (ha e).le (add_nonneg ?_ ?_) <;> split_ifs <;> first | exact abs_nonneg _ | exact le_rfl
    have h8 := (sum_eq_zero_iff_of_nonneg fun e _ => h7 e).1 h6 e (mem_univ e)
    have h9 := (mul_eq_zero.1 h8).resolve_left (ha e).ne'
    have h10 : 0 ≤ if G.fst e = v then w (G.snd e) else 0 := by split_ifs; exacts [abs_nonneg _, le_rfl]
    have h11 : 0 ≤ if G.snd e = v then w (G.fst e) else 0 := by split_ifs; exacts [abs_nonneg _, le_rfl]
    rcases he with ⟨h12, h13⟩ | ⟨h12, h13⟩
    · have : (if G.fst e = v then w (G.snd e) else 0) = 0 := by linarith
      rwa [ite_eq_left h12, h13] at this
    · have : (if G.snd e = v then w (G.fst e) else 0) = 0 := by linarith
      rwa [ite_eq_left h13, h12] at this
  have hpos : ∀ v, x v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨v, hv⟩ := hcon
    obtain ⟨u, hu⟩ := Function.ne_iff.1 hx
    obtain ⟨e, c, d, hc, hd, he⟩ := hG.exit (T := fun v => x v = 0) hv hu
    exact hd (abs_eq_zero.1 (hzero c e d he (abs_eq_zero.2 hc)))
  refine ⟨hpos, fun e => ?_⟩
  have h6 := h5 e
  have h7 : 0 < w (G.fst e) * w (G.snd e) := mul_pos (abs_pos.2 (hpos _)) (abs_pos.2 (hpos _))
  have h8 : a e * 2 * (w (G.fst e) * w (G.snd e) - sg (s e) * (x (G.fst e) * x (G.snd e))) = 0 := by rw [← h6, tw]; ring
  have h9 := (mul_eq_zero.1 h8).resolve_left (mul_pos (ha e) two_pos).ne'
  linarith

variable [DecidableEq E]

/-- The matrix with the opposite sign at an edge that is not a bridge. -/
theorem posDef_flip {e₀ : E} (hG : (G.delete e₀).Connected) {b : V → ℝ} {a : E → ℝ} (ha : ∀ e, 0 < a e) {l t : ℝ}
    (hl : (l • (1 : Matrix V V ℝ) - G.ham b a).PosSemidef) (ht : l ≤ t) :
    (t • (1 : Matrix V V ℝ) - G.ham b (tw (fun e => !decide (e = e₀)) a)).PosDef := by
  have hG' : G.Connected := fun u v => by
    induction hG u v with
    | refl => exact .refl
    | tail _ hbc ih => obtain ⟨e, he⟩ := hbc; exact ih.tail ⟨e.1, he⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, ham_transpose]
  rw [star_trivial, quad_sub]
  have hxx : 0 ≤ x ⬝ᵥ x := sum_nonneg fun v _ => mul_self_nonneg _
  by_contra hcon
  obtain ⟨h1, h2⟩ := perron_pos hG' ha hl hx _ (show l * (x ⬝ᵥ x) ≤ _ by nlinarith)
  have h3 : ∀ v, 0 < x v * x (G.fst e₀) := by
    by_contra h4
    push Not at h4
    obtain ⟨v, hv⟩ := h4
    obtain ⟨e, c, d, hc, hd, he⟩ := hG.exit (T := fun v => 0 < x v * x (G.fst e₀)) (mul_self_pos.2 (h1 _)) (not_lt.2 hv)
    have h5 := h2 e.1
    simp only [e.2, decide_false, Bool.not_false, sg_true, one_mul] at h5
    have h6 : 0 < x c * x d := by
      rcases he with ⟨h7, h8⟩ | ⟨h7, h8⟩
      · rw [← h7, ← h8]; exact h5
      · rw [← h7, ← h8, mul_comm]; exact h5
    refine hd ?_
    have h9 := mul_pos hc h6
    have h10 : x c * x (G.fst e₀) * (x c * x d) = (x c * x c) * (x d * x (G.fst e₀)) := by ring
    rw [h10] at h9
    exact (pos_iff_pos_of_mul_pos h9).1 (mul_self_pos.2 (h1 c))
  have h4 := h2 e₀
  simp only [decide_true, Bool.not_true, sg, Bool.false_eq_true, ite_false] at h4
  have := h3 (G.snd e₀)
  linarith

/-- **The largest eigenvalues.** Below the largest eigenvalue `l` of the matrix with positive weights the two characteristic polynomials have opposite signs. -/
theorem exists_top {e₀ : E} (hG : (G.delete e₀).Connected) (b : V → ℝ) {a : E → ℝ} (ha : ∀ e, 0 < a e) :
    ∃ c l : ℝ, c < l ∧ (∀ t ∈ Set.Ioo c l, (G.ham b a).charpoly.eval t < 0 ∧ 0 < (G.ham b (tw (fun e => !decide (e = e₀)) a)).charpoly.eval t) ∧
      (G.ham b a).charpoly.eval l = 0 ∧ ∀ t, l ≤ t → 0 < (G.ham b (tw (fun e => !decide (e = e₀)) a)).charpoly.eval t := by
  have hG' : G.Connected := fun u v => by
    induction hG u v with
    | refl => exact .refl
    | tail _ hbc ih => obtain ⟨e, he⟩ := hbc; exact ih.tail ⟨e.1, he⟩
  have hdet : ∀ (A : Matrix V V ℝ) (t : ℝ), A.charpoly.eval t = (t • (1 : Matrix V V ℝ) - A).det := fun A t => by
    rw [Matrix.eval_charpoly, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  have hA : (G.ham b a).IsHermitian := by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, ham_transpose]
  have : Nonempty V := ⟨G.fst e₀⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max hA.eigenvalues
  set l := hA.eigenvalues i₀ with hldef
  have hl : (l • (1 : Matrix V V ℝ) - G.ham b a).PosSemidef := by
    have h1 : (l • (1 : Matrix V V ℝ) - G.ham b a).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, ham_transpose]
    rw [h1.posSemidef_iff_eigenvalues_nonneg]
    intro i
    have h2 : h1.eigenvalues i ∈ ({l} : Set ℝ) - spectrum ℝ (G.ham b a) := by
      rw [spectrum.singleton_sub_eq, Algebra.algebraMap_eq_smul_one]; exact h1.eigenvalues_mem_spectrum_real i
    rw [hA.spectrum_real_eq_range_eigenvalues] at h2
    obtain ⟨_, rfl, _, ⟨j, rfl⟩, h3⟩ := Set.mem_sub.1 h2
    have h4 : hA.eigenvalues j ≤ l := hi₀ j
    change 0 ≤ h1.eigenvalues i
    linarith [h3]
  have hminus : ∀ t, l ≤ t → 0 < (G.ham b (tw (fun e => !decide (e = e₀)) a)).charpoly.eval t := fun t ht => by
    rw [hdet]; exact (posDef_flip hG ha hl ht).det_pos
  have hsimple : ∀ i, i ≠ i₀ → hA.eigenvalues i < l := fun i hi => by
    refine lt_of_le_of_ne (hi₀ i) fun h => ?_
    let v := G.fst e₀
    set p : V → ℝ := ⇑(hA.eigenvectorBasis i) with hp
    set q : V → ℝ := ⇑(hA.eigenvectorBasis i₀) with hq
    have h1 : (G.ham b a).mulVec p = l • p := by rw [hp, hA.mulVec_eigenvectorBasis, h]
    have h2 : (G.ham b a).mulVec q = l • q := by rw [hq, hA.mulVec_eigenvectorBasis]
    have hone : tw (fun _ => true) a = a := by funext e; simp [tw]
    have key : ∀ u : V → ℝ, u ≠ 0 → (G.ham b a).mulVec u = l • u → ∀ v, u v ≠ 0 := fun u hu h3 =>
      (perron_pos hG' ha hl hu (fun _ => true) (by rw [hone, h3, dotProduct_smul, smul_eq_mul])).1
    have hin : ∀ i j, (∑ v, hA.eigenvectorBasis i v * hA.eigenvectorBasis j v) = if i = j then 1 else 0 := fun i j => by
      have h3 := orthonormal_iff_ite.1 hA.eigenvectorBasis.orthonormal j i
      rw [PiLp.inner_apply] at h3
      simp only [RCLike.inner_apply, conj_trivial] at h3
      rw [h3]; simp only [eq_comm]
    have hq0 : q ≠ 0 := fun h0 => by
      have h3 := hin i₀ i₀
      rw [← hq, h0] at h3; simp at h3
    have h4 : q v • p - p v • q = 0 := by
      by_contra h5
      refine key _ h5 ?_ v ?_
      · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, h1, h2, smul_sub, smul_comm l, smul_comm l]
      · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h5 : ∑ w, (q v • p - p v • q) w * p w = q v := by
      have h6 := hin i i
      have h7 := hin i i₀
      rw [ite_eq_left rfl] at h6
      rw [ite_eq_right hi] at h7
      have h8 : ∀ w, (q v • p - p v • q) w * p w = q v * (p w * p w) - p v * (p w * q w) := fun w => by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [sum_congr rfl fun w _ => h8 w, sum_sub_distrib, ← mul_sum, ← mul_sum]
      change q v * (∑ w, hA.eigenvectorBasis i w * hA.eigenvectorBasis i w) - p v * (∑ w, hA.eigenvectorBasis i w * hA.eigenvectorBasis i₀ w) = q v
      rw [h6, h7]; ring
    rw [h4] at h5
    simp only [Pi.zero_apply, zero_mul, sum_const_zero] at h5
    exact key q hq0 h2 v h5.symm
  have hplus : ∀ t, (G.ham b a).charpoly.eval t = (t - l) * ∏ i ∈ univ.erase i₀, (t - hA.eigenvalues i) := fun t => by
    rw [hA.charpoly_eq, Polynomial.eval_prod, ← mul_prod_erase _ _ (mem_univ i₀)]
    simp [hldef]
  have hev : ∀ᶠ t in nhds l, (∀ i, i ≠ i₀ → hA.eigenvalues i < t) ∧ 0 < (G.ham b (tw (fun e => !decide (e = e₀)) a)).charpoly.eval t := by
    refine Filter.Eventually.and (Filter.eventually_all.2 fun i => ?_) ?_
    · by_cases hi : i = i₀
      · exact Filter.Eventually.of_forall fun t h => absurd hi h
      · exact (lt_mem_nhds (hsimple i hi)).mono fun t ht _ => ht
    · exact (Polynomial.continuous _).continuousAt.eventually (lt_mem_nhds (hminus l le_rfl))
  obtain ⟨c, u, hcu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hev
  refine ⟨c, l, hcu.1, fun t ht => ?_, by rw [hplus, sub_self, zero_mul], hminus⟩
  obtain ⟨h1, h2⟩ := hsub ⟨ht.1, ht.2.trans hcu.2⟩
  refine ⟨?_, h2⟩
  rw [hplus]
  exact mul_neg_of_neg_of_pos (sub_neg.2 ht.2) (prod_pos fun i hi => sub_pos.2 (h1 i (ne_of_mem_erase hi)))

end IsoDos.Multigraph
