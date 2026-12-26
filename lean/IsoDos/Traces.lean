import IsoDos.Spectral
import IsoDos.Signs
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# From eigenvectors to traces
-/

open Finset

namespace IsoDos.Multigraph

variable {V E : Type*} {G : Multigraph V E} [DecidableEq V] [Fintype V] [Fintype E]

local notation "𝓡" => MvPolynomial (V ⊕ E) ℝ

/-- **Traces.** A matrix field supported on `G` whose quadratic form vanishes at all eigenvectors without zero entries is orthogonal to all
powers of the matrix. -/
theorem trace_eq_zero (hconn : G.Connected) (B : V → MvPolynomial (V ⊕ E) ℝ) (A : E → MvPolynomial (V ⊕ E) ℝ)
    (h : ∀ (z : ℝ) (u : V → ℝ) (a : E → ℝ), 0 < z → (∀ v, u v ≠ 0) →
      let θ : V ⊕ E → ℝ := Sum.elim (fun v => z - (∑ e, a e * ((if G.fst e = v then u (G.snd e) else 0) + if G.snd e = v then u (G.fst e) else 0)) / u v) a
      ∑ v, MvPolynomial.eval θ (B v) * (u v * u v) + ∑ e, MvPolynomial.eval θ (A e) * (u (G.fst e) * u (G.snd e) + u (G.snd e) * u (G.fst e)) = 0)
    (b : V → ℝ) (a : E → ℝ) (k : ℕ) :
    Matrix.trace (G.ham b a ^ k * G.ham (fun v => MvPolynomial.eval (Sum.elim b a) (B v)) fun e => MvPolynomial.eval (Sum.elim b a) (A e)) = 0 := by
  let Hg : Matrix V V 𝓡 := G.ham (fun v => MvPolynomial.X (.inl v)) fun e => MvPolynomial.X (.inr e)
  let Δg : Matrix V V 𝓡 := G.ham B A
  let M : Matrix V V (Polynomial 𝓡) := 1 - (Polynomial.X : Polynomial 𝓡) • Hg.map Polynomial.C
  let Q : Polynomial 𝓡 := Matrix.trace (M.adjugate * Δg.map Polynomial.C)
  have hHg : ∀ b a, Hg.map (MvPolynomial.eval (Sum.elim b a)) = G.ham b a := fun b a => by
    simp only [Hg]; rw [ham_map]; simp
  have hΔg : ∀ θ, Δg.map (MvPolynomial.eval θ) = G.ham (fun v => MvPolynomial.eval θ (B v)) fun e => MvPolynomial.eval θ (A e) := fun θ => by
    simp only [Δg]; rw [ham_map]
  have hbig : ∀ l, Fintype.card V ≤ l → Q.coeff l = 0 := fun l hl => by
    simp only [Q, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C]
    exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => by rw [coeff_adjugate_eq_zero Hg i j hl, zero_mul]
  have hQ : ∀ {K : Type _} [CommRing K] (φ : Polynomial 𝓡 →+* K), φ Q =
      Matrix.trace ((1 - φ Polynomial.X • Hg.map fun r => φ (Polynomial.C r)).adjugate * Δg.map fun r => φ (Polynomial.C r)) := fun φ => by
    have h1 : φ.mapMatrix M = 1 - φ Polynomial.X • Hg.map fun r => φ (Polynomial.C r) := by
      ext i j
      simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_mul]
      congr 1
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [← h1, ← RingHom.map_adjugate]
    simp only [Q, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, map_sum, map_mul, RingHom.mapMatrix_apply, Matrix.map_apply]
  have hc : ∀ l < Fintype.card V, Q.coeff (Fintype.card V - 1 - l) = 0 := by
    refine dense hconn (fun l => Q.coeff (Fintype.card V - 1 - l)) fun z u a hz hu => ?_
    have h1 := h z u a hz hu
    set b : V → ℝ := fun v => z - (∑ e, a e * ((if G.fst e = v then u (G.snd e) else 0) + if G.snd e = v then u (G.fst e) else 0)) / u v with hb
    simp only at h1
    by_cases hne : Nonempty V
    swap
    · have : Fintype.card V = 0 := Fintype.card_eq_zero_iff.2 (not_nonempty_iff.1 hne)
      rw [this]; simp
    obtain ⟨i₀⟩ := hne
    have hcard : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨i₀⟩
    have h2 : (G.ham b a).mulVec u = z • u := by
      funext i
      rw [ham_mulVec, Pi.smul_apply, smul_eq_mul, hb]
      field_simp [hu i]
      ring
    have h3 : (1 - z⁻¹ • G.ham b a).mulVec u = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, h2, smul_smul, inv_mul_cancel₀ hz.ne', one_smul, sub_self]
    have h4 := trace_adjugate_mul (M := 1 - z⁻¹ • G.ham b a) (Δ := G.ham (fun v => MvPolynomial.eval (Sum.elim b a) (B v)) fun e => MvPolynomial.eval (Sum.elim b a) (A e))
      (by rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, ham_transpose]) h3 (hu i₀) (by rw [sum_ham]; exact h1)
    have h5 := hQ (Polynomial.eval₂RingHom (MvPolynomial.eval (Sum.elim b a)) z⁻¹)
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C] at h5
    rw [hHg, hΔg, h4, Polynomial.eval₂_eq_sum_range' _ (n := Fintype.card V)
      (Nat.lt_of_le_of_lt (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun m hm => hbig m (by omega)) (Nat.sub_lt hcard one_pos)),
      ← Finset.sum_range_reflect] at h5
    have h6 : z ^ (Fintype.card V - 1) * ∑ j ∈ range (Fintype.card V), MvPolynomial.eval (Sum.elim b a) (Q.coeff (Fintype.card V - 1 - j)) * z⁻¹ ^ (Fintype.card V - 1 - j) = 0 := by
      rw [h5, mul_zero]
    rw [← h6, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' : Fintype.card V - 1 = j + (Fintype.card V - 1 - j) := by have := mem_range.1 hj; omega
    have h7 : z ^ (Fintype.card V - 1) * z⁻¹ ^ (Fintype.card V - 1 - j) = z ^ j := by
      nth_rw 1 [hj']
      rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz.ne', one_pow, mul_one]
    rw [← h7]; ring
  have hQ0 : Q = 0 := Polynomial.ext fun l => by
    rw [Polynomial.coeff_zero]
    by_cases hl : l < Fintype.card V
    · have := hc (Fintype.card V - 1 - l) (by omega)
      rwa [show Fintype.card V - 1 - (Fintype.card V - 1 - l) = l by omega] at this
    · exact hbig l (by omega)
  have h1 := hQ ((Polynomial.coeToPowerSeries.ringHom (R := ℝ)).comp (Polynomial.mapRingHom (MvPolynomial.eval (Sum.elim b a))))
  have h2 : ∀ r : 𝓡, ((Polynomial.coeToPowerSeries.ringHom (R := ℝ)).comp (Polynomial.mapRingHom (MvPolynomial.eval (Sum.elim b a)))) (Polynomial.C r) =
      PowerSeries.C (MvPolynomial.eval (Sum.elim b a) r) := fun r => by simp
  have h3 : ((Polynomial.coeToPowerSeries.ringHom (R := ℝ)).comp (Polynomial.mapRingHom (MvPolynomial.eval (Sum.elim b a)))) Polynomial.X =
      PowerSeries.X := by simp
  simp only [h2, h3] at h1
  rw [hQ0, map_zero] at h1
  have h4 : ∀ N : Matrix V V 𝓡, (N.map fun r => (PowerSeries.C (MvPolynomial.eval (Sum.elim b a) r) : PowerSeries ℝ)) =
      (N.map (MvPolynomial.eval (Sum.elim b a))).map PowerSeries.C := fun N => by ext1 i j; rfl
  rw [h4, h4, hHg, hΔg] at h1
  change 0 = Matrix.trace ((one_sub (G.ham b a)).adjugate * _) at h1
  rw [eq_smul_res (Matrix.mul_adjugate (one_sub (G.ham b a))), Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at h1
  have h5 : (one_sub (G.ham b a)).det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det (one_sub_mul_res (G.ham b a))
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  rw [← coeff_trace_res, (mul_eq_zero.1 h1.symm).resolve_left h5, map_zero]

end IsoDos.Multigraph
