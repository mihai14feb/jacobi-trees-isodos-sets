import IsoDos.OneCycle
import IsoDos.Perron
import IsoDos.Moments

/-!
# The IsoDOS set of a tree and of a graph with one cycle

* `mem_isoDos_tree`: on a finite tree the IsoDOS set consists of the parameters with positive weights for which the Jacobi matrix of the finite tree
  has the same characteristic polynomial.
* `mem_isoDos_cycle`: on a graph with one cycle the IsoDOS set consists of the parameters with positive weights for which the Jacobi matrix of the
  finite graph and the matrix with the opposite sign at one edge of the cycle both have the same characteristic polynomials.
-/

open Finset PowerSeries

namespace IsoDos

local notation "𝓢" => PowerSeries ℝ

theorem ld_injective {M M' : 𝓢} (h : constantCoeff M = 1) (h' : constantCoeff M' = 1) (hld : ld M = ld M') : M = M' := by
  have h1 : M' * M'⁻¹ = 1 := isUnit_of_coeff (by rw [h']; exact one_ne_zero)
  have h2 : constantCoeff M'⁻¹ = 1 := by
    have := congrArg constantCoeff h1
    rwa [map_mul, h', one_mul, map_one] at this
  have h3 : ld (M' * M'⁻¹) = 0 := by rw [h1]; simp [ld]
  rw [ld_mul (by rw [h']; exact one_ne_zero) (by rw [h2]; exact one_ne_zero)] at h3
  have h4 : ld (M * M'⁻¹) = 0 := by rw [ld_mul (by rw [h]; exact one_ne_zero) (by rw [h2]; exact one_ne_zero), hld, h3]
  have h5 : constantCoeff (M * M'⁻¹) = 1 := by rw [map_mul, h, h2, one_mul]
  have h6 : (M * M'⁻¹) * (M * M'⁻¹)⁻¹ = 1 := isUnit_of_coeff (by rw [h5]; exact one_ne_zero)
  have h7 : d⁄dX (M * M'⁻¹) = 0 := by
    have h8 : X * d⁄dX (M * M'⁻¹) = 0 := by
      have : X * d⁄dX (M * M'⁻¹) * (M * M'⁻¹)⁻¹ = 0 := h4
      calc X * d⁄dX (M * M'⁻¹) = X * d⁄dX (M * M'⁻¹) * (M * M'⁻¹)⁻¹ * (M * M'⁻¹) := by linear_combination (-(X * d⁄dX (M * M'⁻¹))) * h6
        _ = 0 := by rw [this, zero_mul]
    exact (mul_eq_zero.1 h8).resolve_left X_ne_zero
  have h9 : M * M'⁻¹ = 1 := derivative.ext (by rw [h7]; simp) (by rw [h5, map_one])
  calc M = M * M'⁻¹ * M' := by linear_combination (-M) * h1
    _ = M' := by rw [h9, one_mul]

namespace Multigraph

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] {G : Multigraph V E}

/-- **Uniqueness.** On a graph with one cycle the moments determine the two characteristic polynomials. -/
theorem cycle_charpoly {e₀ : E} (hG : (G.delete e₀).Connected) (hq : Fintype.card E = Fintype.card V) {b b' : V → ℝ} {a a' : E → ℝ}
    (ha : ∀ e, 0 < a e) (ha' : ∀ e, 0 < a' e)
    (h : ∀ k, ∑ v, G.walkMoment v b' (fun γ => a' γ.1) k = ∑ v, G.walkMoment v b (fun γ => a γ.1) k) :
    (G.ham b' a').charpoly = (G.ham b a).charpoly ∧ (G.ham b' (tw (flip e₀) a')).charpoly = (G.ham b (tw (flip e₀) a)).charpoly := by
  obtain ⟨u, f, hu, hf, h1, h2, h3⟩ := G.exists_unit_solution b a
  obtain ⟨u', f', hu', hf', h1', h2', h3'⟩ := G.exists_unit_solution b' a'
  obtain ⟨M, hM, hQ⟩ := cycle_quadratic hG hq b a hu hf h1 h2
  obtain ⟨M', hM', hQ'⟩ := cycle_quadratic hG hq b' a' hu' hf' h1' h2'
  have hP : ∀ {u : V → 𝓢} {f : E → 𝓢} {M : 𝓢}, (∀ v, constantCoeff (u v) = 1) → (∀ e, constantCoeff (f e) = 0) → M * ∏ v, u v = ∏ e, (1 + f e) →
      constantCoeff M = 1 := fun hu hf hM => by
    have := congrArg constantCoeff hM
    simpa [map_mul, map_prod, hu, hf] using this
  have h6 : ∀ {b : V → ℝ} {a : E → ℝ} {u : V → 𝓢} {f : E → 𝓢} {M : 𝓢}, (∀ v, constantCoeff (u v) = 1) → (∀ e, constantCoeff (f e) = 0) →
      (∀ v, u v * (1 - X * C (b v)) = 1 + ∑ e, ((if G.fst e = v then f e else 0) + if G.snd e = v then f e else 0)) →
      (∀ e, f e * (1 + f e) = C (a e ^ 2) * (X * u (G.fst e)) * (X * u (G.snd e))) → M * ∏ v, u v = ∏ e, (1 + f e) →
      ∑ v, u v = Fintype.card V - ld M := fun {b a u f M} hu hf h1 h2 hM => by
    have h7 : constantCoeff (∏ v, u v) ≠ 0 := by rw [map_prod]; simp [hu]
    rw [G.trace_formula hu hf h1 h2, ← hM, ld_mul (by rw [hP hu hf hM]; exact one_ne_zero) h7]; ring
  have hMM : M' = M := by
    refine ld_injective (hP hu' hf' hM') (hP hu hf hM) ?_
    have h8 : ∑ v, u' v = ∑ v, u v := by
      ext k; rw [map_sum, map_sum]; simpa only [h3, h3'] using h k
    rw [h6 hu hf h1 h2 hM, h6 hu' hf' h1' h2' hM'] at h8
    exact sub_right_injective h8
  rw [hMM] at hQ'
  simp only [det_one_sub_eq, ← Polynomial.coeToPowerSeries.ringHom_apply] at hQ hQ'
  set p := (G.ham b a).charpolyRev with hp
  set m := (G.ham b (tw (flip e₀) a)).charpolyRev with hm
  set p' := (G.ham b' a').charpolyRev with hp'
  set m' := (G.ham b' (tw (flip e₀) a')).charpolyRev with hm'
  obtain ⟨c, l, hcl, h7, h8, h9⟩ := exists_top hG b ha
  obtain ⟨c', l', -, -, h8', h9'⟩ := exists_top hG b' ha'
  -- the sums agree
  have hT : p' + m' - (p + m) = 0 := by
    have h10 : (4 * ((p' - m') ^ 2 - (p - m) ^ 2) - 8 * (p' + m' - (p + m)) * (p + m)) ^ 2 = 256 * (p' + m' - (p + m)) ^ 2 * (p * m) := by
      apply Polynomial.coe_injective ℝ
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, ← Polynomial.coeToPowerSeries.ringHom_apply]
      simp only [map_sub, map_mul, map_pow, map_add, map_ofNat]
      set φ := Polynomial.coeToPowerSeries.ringHom (R := ℝ)
      have e1 : 8 * (φ p' + φ m' - (φ p + φ m)) * M = (φ p' - φ m') ^ 2 - (φ p - φ m) ^ 2 := by linear_combination hQ - hQ'
      have e2 : (4 * M - (φ p + φ m)) ^ 2 = 4 * (φ p * φ m) := by linear_combination hQ
      linear_combination (-4 * (4 * ((φ p' - φ m') ^ 2 - (φ p - φ m) ^ 2) + 32 * (φ p' + φ m' - (φ p + φ m)) * M -
        16 * (φ p' + φ m' - (φ p + φ m)) * (φ p + φ m))) * e1 + 64 * (φ p' + φ m' - (φ p + φ m)) ^ 2 * e2
    have hinf : ((fun t : ℝ => t⁻¹) '' (Set.Ioo c l \ {0})).Infinite :=
      ((Set.Ioo_infinite hcl).diff (Set.finite_singleton 0)).image inv_injective.injOn
    refine Polynomial.eq_zero_of_infinite_isRoot _ (hinf.mono ?_)
    rintro _ ⟨t, ⟨ht, ht0⟩, rfl⟩
    obtain ⟨h11, h12⟩ := h7 t ht
    have ht0' : t ≠ 0 := ht0
    change (G.ham b (tw (flip e₀) a)).charpoly.eval t > 0 at h12
    rw [← eval_charpolyRev_inv _ ht0', ← hp] at h11
    rw [← eval_charpolyRev_inv _ ht0', ← hm] at h12
    have h13 : p.eval t⁻¹ * m.eval t⁻¹ < 0 := by
      have h14 := mul_neg_of_neg_of_pos h11 h12
      have h15 : 0 < (t ^ Fintype.card V) ^ 2 := by positivity
      by_contra h16
      push Not at h16
      have := mul_nonneg h16 h15.le
      nlinarith
    have h17 := congrArg (Polynomial.eval t⁻¹) h10
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat] at h17
    have h18 : 0 ≤ (Polynomial.eval t⁻¹ (4 * ((p' - m') ^ 2 - (p - m) ^ 2) - 8 * (p' + m' - (p + m)) * (p + m))) ^ 2 := sq_nonneg _
    rw [h17] at h18
    change Polynomial.eval t⁻¹ (p' + m' - (p + m)) = 0
    by_contra h19
    have h20 : 0 < (Polynomial.eval t⁻¹ (p' + m' - (p + m))) ^ 2 := by positivity
    have := mul_neg_of_pos_of_neg (mul_pos (by norm_num : (0 : ℝ) < 256) h20) h13
    linarith
  -- the differences agree up to the sign
  have hD : (p' - m' - (p - m)) * (p' - m' + (p - m)) = 0 := by
    apply Polynomial.coe_injective ℝ
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, ← Polynomial.coeToPowerSeries.ringHom_apply]
    have hT' := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℝ)) hT
    simp only [map_sub, map_mul, map_add, map_zero] at hT' ⊢
    linear_combination hQ' - hQ + 8 * M * hT'
  have two : (2 : Polynomial ℝ) ≠ 0 := two_ne_zero
  rcases mul_eq_zero.1 hD with hD | hD
  · have e1 : p' = p := sub_eq_zero.1 ((mul_eq_zero.1 (show 2 * (p' - p) = 0 by linear_combination hT + hD)).resolve_left two)
    have e2 : m' = m := sub_eq_zero.1 ((mul_eq_zero.1 (show 2 * (m' - m) = 0 by linear_combination hT - hD)).resolve_left two)
    exact ⟨charpoly_congr e1, charpoly_congr e2⟩
  · exfalso
    have e1 : p' = m := sub_eq_zero.1 ((mul_eq_zero.1 (show 2 * (p' - m) = 0 by linear_combination hT + hD)).resolve_left two)
    have e2 : m' = p := sub_eq_zero.1 ((mul_eq_zero.1 (show 2 * (m' - p) = 0 by linear_combination hT - hD)).resolve_left two)
    have e3 := charpoly_congr e1
    have e4 := charpoly_congr e2
    rcases le_total l l' with h10 | h10
    · have h11 := h9 l' h10
      change 0 < (G.ham b (tw (flip e₀) a)).charpoly.eval l' at h11
      rw [← e3, h8'] at h11
      exact lt_irrefl _ h11
    · have h11 := h9' l h10
      change 0 < (G.ham b' (tw (flip e₀) a')).charpoly.eval l at h11
      rw [e4, h8] at h11
      exact lt_irrefl _ h11

theorem mem_isoDos_iff_moments [Nonempty V] {θ θ' : (V → ℝ) × (E → ℝ)} : θ' ∈ G.isoDos θ ↔ (∀ e, 0 < θ'.2 e) ∧
    ∀ k, ∑ v, G.walkMoment v θ'.1 (fun γ => θ'.2 γ.1) k = ∑ v, G.walkMoment v θ.1 (fun γ => θ.2 γ.1) k := by
  simp only [mem_isoDos_iff, eval_mom]

/-- **The IsoDOS set of a finite tree.** -/
theorem mem_isoDos_tree (hG : G.Connected) (hq : Fintype.card V = Fintype.card E + 1) {θ θ' : (V → ℝ) × (E → ℝ)} :
    θ' ∈ G.isoDos θ ↔ (∀ e, 0 < θ'.2 e) ∧ (G.ham θ'.1 θ'.2).charpoly = (G.ham θ.1 θ.2).charpoly := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  rw [mem_isoDos_iff_moments, charpoly_eq_iff]
  simp only [tree_moments hG hq]

/-- **The IsoDOS set of a graph with one cycle.** Here `e₀` is any edge of the cycle. -/
theorem mem_isoDos_cycle {e₀ : E} (hG : (G.delete e₀).Connected) (hq : Fintype.card E = Fintype.card V) {θ θ' : (V → ℝ) × (E → ℝ)}
    (hθ : ∀ e, 0 < θ.2 e) : θ' ∈ G.isoDos θ ↔ (∀ e, 0 < θ'.2 e) ∧ (G.ham θ'.1 θ'.2).charpoly = (G.ham θ.1 θ.2).charpoly ∧
      (G.ham θ'.1 (tw (flip e₀) θ'.2)).charpoly = (G.ham θ.1 (tw (flip e₀) θ.2)).charpoly := by
  have : Nonempty V := ⟨G.fst e₀⟩
  rw [mem_isoDos_iff_moments]
  refine and_congr_right fun h => ⟨fun h1 => cycle_charpoly hG hq hθ h h1, fun h1 k => ?_⟩
  rw [charpoly_eq_iff, charpoly_eq_iff] at h1
  exact cycle_moments hG hq (fun k _ => h1.1 _) (fun k _ => h1.2 _) k

end Multigraph

end IsoDos
