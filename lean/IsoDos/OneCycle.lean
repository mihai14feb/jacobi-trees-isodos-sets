import IsoDos.TreeInverse
import IsoDos.Cobound
import IsoDos.Newton
import IsoDos.Theta

/-!
# Graphs with one cycle

On a graph with one cycle the moments of the density of states are determined by the traces of the powers of two matrices: the Jacobi matrix of
the finite graph, and the same matrix with the opposite sign on one edge of the cycle. On a tree they are the traces of the powers of the
Jacobi matrix.
-/

open Finset PowerSeries

namespace IsoDos.Multigraph

local notation "𝓢" => PowerSeries ℝ

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] {G : Multigraph V E}

omit [DecidableEq E] in
theorem ham_one_sub (b : V → ℝ) (a : E → ℝ) : G.ham (fun v => 1 - X * C (b v)) (fun e => -(X * C (a e))) = one_sub (G.ham b a) := by
  ext1 i j
  rw [one_sub, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, ham_apply, ham_apply, smul_eq_mul, map_add, map_sum, mul_add, mul_sum, Matrix.one_apply]
  have h1 : ∀ e, X * C (a e * ((if G.fst e = i ∧ G.snd e = j then 1 else 0) + if G.snd e = i ∧ G.fst e = j then 1 else 0)) =
      -(-(X * C (a e)) * ((if G.fst e = i ∧ G.snd e = j then 1 else 0) + if G.snd e = i ∧ G.fst e = j then 1 else 0) : 𝓢) := fun e => by
    simp only [map_mul, map_add, apply_ite C, map_one, map_zero]; ring
  simp only [h1, sum_neg_distrib]
  by_cases h : i = j <;> simp [h] <;> ring

/-- **The moments on a tree** are the traces of the powers of the matrix. -/
theorem tree_moments (hG : G.Connected) (hq : Fintype.card V = Fintype.card E + 1) (b : V → ℝ) (a : E → ℝ) (k : ℕ) :
    ∑ v, G.walkMoment v b (fun γ => a γ.1) k = Matrix.trace (G.ham b a ^ k) := by
  obtain ⟨u, f, hu, hf, h1, h2, h3⟩ := G.exists_unit_solution b a
  obtain ⟨R, hR, hRu, -⟩ := tree_inverse hG hq (c := fun e => X * C (a e)) hu hf h1 fun e => by rw [h2, map_pow]; ring
  rw [ham_one_sub] at hR
  have h4 : R = res (G.ham b a) := by
    rw [← one_mul R, ← res_mul_one_sub (G.ham b a), mul_assoc, hR, mul_one]
  simp only [← h3, ← hRu, h4, coeff_res]; rfl

/-- The sign vector with the opposite sign at one edge. -/
def flip (e₀ : E) (e : E) : Bool := !decide (e = e₀)

omit [Fintype V] in
theorem star_delete (e₀ : E) (f : E → 𝓢) (v : V) : ∑ e, ((if G.fst e = v then f e else 0) + if G.snd e = v then f e else 0) =
    ((if G.fst e₀ = v then f e₀ else 0) + if G.snd e₀ = v then f e₀ else 0) +
      ∑ e : {e // e ≠ e₀}, ((if (G.delete e₀).fst e = v then f e else 0) + if (G.delete e₀).snd e = v then f e else 0) := by
  rw [← add_sum_erase _ _ (mem_univ e₀)]
  congr 1
  exact (sum_subtype _ (by simp) _)

/-- **The quadratic equation.** -/
theorem cycle_quadratic {e₀ : E} (hG : (G.delete e₀).Connected) (hq : Fintype.card E = Fintype.card V) (b : V → ℝ) (a : E → ℝ) {u : V → 𝓢} {f : E → 𝓢}
    (hu : ∀ v, constantCoeff (u v) = 1) (hf : ∀ e, constantCoeff (f e) = 0)
    (h1 : ∀ v, u v * (1 - X * C (b v)) = 1 + ∑ e, ((if G.fst e = v then f e else 0) + if G.snd e = v then f e else 0))
    (h2 : ∀ e, f e * (1 + f e) = C (a e ^ 2) * (X * u (G.fst e)) * (X * u (G.snd e))) :
    ∃ M : 𝓢, M * ∏ v, u v = ∏ e, (1 + f e) ∧
      16 * M ^ 2 - 8 * ((one_sub (G.ham b a)).det + (one_sub (G.ham b (tw (flip e₀) a))).det) * M +
        ((one_sub (G.ham b a)).det - (one_sub (G.ham b (tw (flip e₀) a))).det) ^ 2 = 0 := by
  have hcE : Fintype.card {e // e ≠ e₀} + 1 = Fintype.card E := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have := Fintype.card_pos_iff.2 ⟨e₀⟩
    omega
  have hui : ∀ v, u v * (u v)⁻¹ = 1 := fun v => PowerSeries.mul_inv_cancel _ (by rw [hu]; exact one_ne_zero)
  set x := G.fst e₀ with hx
  set y := G.snd e₀ with hy
  set F := f e₀ with hF
  let d' : V → 𝓢 := fun v => 1 - X * C (b v) - ((if x = v then F * (u x)⁻¹ else 0) + if y = v then F * (u y)⁻¹ else 0)
  obtain ⟨R, hR, hRu, hdet⟩ := tree_inverse (G := G.delete e₀) hG (by omega) (d := d') (c := fun e => X * C (a e)) (u := u) (f := fun e => f e) hu
    (fun e => hf e) (fun v => by
      have h3 := h1 v
      rw [star_delete e₀] at h3
      have h4 : u v * ((if x = v then F * (u x)⁻¹ else 0) + if y = v then F * (u y)⁻¹ else 0) = (if x = v then F else 0) + if y = v then F else 0 := by
        rw [mul_add]
        congr 1
        · by_cases h : x = v
          · rw [← h]; simp only [ite_true]; linear_combination F * hui x
          · simp [h]
        · by_cases h : y = v
          · rw [← h]; simp only [ite_true]; linear_combination F * hui y
          · simp [h]
      change u v * (_ - _) = _
      rw [mul_sub, h4, h3]; ring) fun e => by rw [h2, map_pow]; simp only [delete]; ring
  set N := (G.delete e₀).ham d' fun e => -(X * C (a e)) with hN
  have hRN : N⁻¹ = R := Matrix.inv_eq_right_inv hR
  have hsym : R x y = R y x := by
    have h3 : N.transpose = N := ham_transpose _ _ _
    rw [← hRN, ← Matrix.transpose_apply N⁻¹, Matrix.transpose_nonsing_inv, h3]
  have hunit : IsUnit N.det := by
    have := congrArg Matrix.det hR
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact IsUnit.of_mul_eq_one _ this
  -- the two matrices are perturbations of rank two
  have key : ∀ t : ℝ, t ^ 2 = 1 → (G.ham (fun v => 1 - X * C (b v)) (fun e => -(X * C ((if e = e₀ then t else 1) * a e)))).det =
      N.det * (1 + F + F * R x y ^ 2 * ((u x)⁻¹ * (u y)⁻¹) - 2 * (X * C (t * a e₀)) * R x y) := fun t ht => by
    set c := X * C (t * a e₀) with hc
    have hc2 : c ^ 2 * (u x * u y) = F * (1 + F) := by
      have h3 := h2 e₀
      have h4 : C (a e₀ ^ 2) = C (t * a e₀) ^ 2 := by rw [← map_pow, mul_pow, ht, one_mul]
      rw [h4] at h3
      rw [hc]; linear_combination -h3
    let U : Matrix V (Fin 2) 𝓢 := Matrix.of fun i j => if j = 0 then (if x = i then 1 else 0) else if y = i then 1 else 0
    let W : Matrix (Fin 2) V 𝓢 := Matrix.of fun j i => if j = 0 then F * (u x)⁻¹ * (if x = i then 1 else 0) - c * (if y = i then 1 else 0) else
      F * (u y)⁻¹ * (if y = i then 1 else 0) - c * if x = i then 1 else 0
    have h3 : G.ham (fun v => 1 - X * C (b v)) (fun e => -(X * C ((if e = e₀ then t else 1) * a e))) = N + U * W := by
      ext1 i j
      rw [Matrix.add_apply, hN, ham_apply, ham_apply, Matrix.mul_apply, Fin.sum_univ_two, ← add_sum_erase _ _ (mem_univ e₀)]
      have h4 : ∑ e ∈ univ.erase e₀, -(X * C ((if e = e₀ then t else 1) * a e)) * ((if G.fst e = i ∧ G.snd e = j then (1 : 𝓢) else 0) + if G.snd e = i ∧ G.fst e = j then 1 else 0) =
          ∑ e : {e // e ≠ e₀}, -(X * C (a e)) * ((if (G.delete e₀).fst e = i ∧ (G.delete e₀).snd e = j then (1 : 𝓢) else 0) +
            if (G.delete e₀).snd e = i ∧ (G.delete e₀).fst e = j then 1 else 0) := by
        rw [sum_subtype (p := fun e => e ≠ e₀) _ (by simp)]
        refine sum_congr rfl fun e _ => ?_
        rw [ite_eq_right e.2, one_mul]; rfl
      rw [h4]
      simp only [U, W, Matrix.of_apply, ite_true, one_ne_zero, ite_false, d', ← hx, ← hy, ← hc]
      have h5 : ∀ (p q : Prop) [Decidable p] [Decidable q], (if p ∧ q then (1 : 𝓢) else 0) = (if p then 1 else 0) * if q then 1 else 0 := fun p q _ _ => by
        by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
      have h6 : (if i = j then (if x = i then F * (u x)⁻¹ else 0) + (if y = i then F * (u y)⁻¹ else 0) else (0 : 𝓢)) =
          F * (u x)⁻¹ * ((if x = i then 1 else 0) * if x = j then 1 else 0) + F * (u y)⁻¹ * ((if y = i then 1 else 0) * if y = j then 1 else 0) := by
        by_cases h : i = j
        · subst h; by_cases h7 : x = i <;> by_cases h8 : y = i <;> simp [h7, h8]
        · have h7 : ∀ w : V, (if w = i then (1 : 𝓢) else 0) * (if w = j then 1 else 0) = 0 := fun w => by
            by_cases h7 : w = i
            · subst h7; simp [h]
            · simp [h7]
          rw [h7, h7]; simp [h]
      have h7 : (if i = j then 1 - X * C (b i) - ((if x = i then F * (u x)⁻¹ else 0) + if y = i then F * (u y)⁻¹ else 0) else (0 : 𝓢)) =
          (if i = j then 1 - X * C (b i) else 0) - if i = j then (if x = i then F * (u x)⁻¹ else 0) + (if y = i then F * (u y)⁻¹ else 0) else 0 := by
        by_cases h : i = j <;> simp [h]
      rw [h7, h6, h5, h5]; ring
    rw [h3, Matrix.det_add_mul _ _ hunit, hRN]
    congr 1
    have hU : ∀ (j : Fin 2) (A : Matrix (Fin 2) V 𝓢) (i : Fin 2), (A * U) i j = if j = 0 then A i x else A i y := fun j A i => by
      rw [Matrix.mul_apply]
      by_cases h : j = 0 <;> simp [U, h]
    have hW : ∀ (i : Fin 2) (w : V), (W * R) i w = if i = 0 then F * (u x)⁻¹ * R x w - c * R y w else F * (u y)⁻¹ * R y w - c * R x w := fun i w => by
      rw [Matrix.mul_apply]
      by_cases h : i = 0 <;> simp [W, h, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
    rw [Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, hU, hW, ite_true, one_ne_zero, ite_false, Matrix.one_apply_ne zero_ne_one, Matrix.one_apply_ne one_ne_zero, hRu, ← hsym]
    have h8 := hui x
    have h9 := hui y
    set ix := (u x)⁻¹
    set iy := (u y)⁻¹
    set r := R x y
    have h10 : c ^ 2 = F * (1 + F) * (ix * iy) := by linear_combination (ix * iy) * hc2 - (c ^ 2 * (u y * iy)) * h8 - c ^ 2 * h9
    linear_combination (F * (1 + F)) * h8 + (F * (1 + F) + F ^ 2 * (u x * ix - 1)) * h9 + r ^ 2 * h10 - hc2
  have hP : one_sub (G.ham b a) = G.ham (fun v => 1 - X * C (b v)) (fun e => -(X * C ((if e = e₀ then (1 : ℝ) else 1) * a e))) := by
    rw [ham_one_sub]; simp
  have hM : one_sub (G.ham b (tw (flip e₀) a)) = G.ham (fun v => 1 - X * C (b v)) (fun e => -(X * C ((if e = e₀ then (-1 : ℝ) else 1) * a e))) := by
    rw [ham_one_sub]; congr 1; congr 1; funext e
    by_cases h : e = e₀ <;> simp [tw, flip, sg, h]
  refine ⟨N.det * (1 + F), ?_, ?_⟩
  · have h3 : ∏ e, (1 + f e) = (1 + F) * ∏ e : {e // e ≠ e₀}, (1 + f e) := by
      rw [← mul_prod_erase _ _ (mem_univ e₀)]
      congr 1
      exact prod_subtype _ (by simp) _
    rw [h3, ← hdet]; ring
  · rw [hP, hM, key 1 (by norm_num), key (-1) (by norm_num)]
    have h3 := h2 e₀
    have h8 := hui x
    have h9 := hui y
    have h4 : C (a e₀ ^ 2) = C (a e₀) ^ 2 := map_pow _ _ _
    rw [h4] at h3
    simp only [one_mul, neg_mul, map_neg]
    set ix := (u x)⁻¹
    set iy := (u y)⁻¹
    set r := R x y
    have h10 : (X * C (a e₀)) ^ 2 = F * (1 + F) * (ix * iy) := by
      linear_combination (-(ix * iy)) * h3 - ((X * C (a e₀)) ^ 2 * (u y * iy)) * h8 - (X * C (a e₀)) ^ 2 * h9
    linear_combination (16 * N.det ^ 2 * r ^ 2) * h10

/-- **The moments on a graph with one cycle** are determined by the traces of the first `card V` powers of the two matrices. -/
theorem cycle_moments {e₀ : E} (hG : (G.delete e₀).Connected) (hq : Fintype.card E = Fintype.card V) {b b' : V → ℝ} {a a' : E → ℝ}
    (h : ∀ k < Fintype.card V, Matrix.trace (G.ham b a ^ (k + 1)) = Matrix.trace (G.ham b' a' ^ (k + 1)))
    (h' : ∀ k < Fintype.card V, Matrix.trace (G.ham b (tw (flip e₀) a) ^ (k + 1)) = Matrix.trace (G.ham b' (tw (flip e₀) a') ^ (k + 1))) (k : ℕ) :
    ∑ v, G.walkMoment v b (fun γ => a γ.1) k = ∑ v, G.walkMoment v b' (fun γ => a' γ.1) k := by
  obtain ⟨u, f, hu, hf, h1, h2, h3⟩ := G.exists_unit_solution b a
  obtain ⟨u', f', hu', hf', h1', h2', h3'⟩ := G.exists_unit_solution b' a'
  obtain ⟨M, hM, hQ⟩ := cycle_quadratic hG hq b a hu hf h1 h2
  obtain ⟨M', hM', hQ'⟩ := cycle_quadratic hG hq b' a' hu' hf' h1' h2'
  have hP : ∀ {u : V → 𝓢} {f : E → 𝓢} {M : 𝓢}, (∀ v, constantCoeff (u v) = 1) → (∀ e, constantCoeff (f e) = 0) → M * ∏ v, u v = ∏ e, (1 + f e) →
      constantCoeff M = 1 := fun hu hf hM => by
    have := congrArg constantCoeff hM
    simpa [map_mul, map_prod, hu, hf] using this
  have hMM : M = M' := by
    rw [← det_one_sub_congr h, ← det_one_sub_congr h'] at hQ'
    set A := (one_sub (G.ham b a)).det with hA
    set B := (one_sub (G.ham b (tw (flip e₀) a))).det with hB
    have h4 : (M - M') * (16 * (M + M') - 8 * (A + B)) = 0 := by linear_combination hQ - hQ'
    refine sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right fun h0 => ?_)
    have h5 := congrArg constantCoeff h0
    rw [map_sub, map_mul, map_mul, map_add, map_add, hP hu hf hM, hP hu' hf' hM', hA, hB, constantCoeff_det_one_sub, constantCoeff_det_one_sub, map_ofNat,
      map_ofNat] at h5
    norm_num at h5
  have h6 : ∀ {b : V → ℝ} {a : E → ℝ} {u : V → 𝓢} {f : E → 𝓢} {M : 𝓢}, (∀ v, constantCoeff (u v) = 1) → (∀ e, constantCoeff (f e) = 0) →
      (∀ v, u v * (1 - X * C (b v)) = 1 + ∑ e, ((if G.fst e = v then f e else 0) + if G.snd e = v then f e else 0)) →
      (∀ e, f e * (1 + f e) = C (a e ^ 2) * (X * u (G.fst e)) * (X * u (G.snd e))) → M * ∏ v, u v = ∏ e, (1 + f e) →
      ∑ v, u v = Fintype.card V - ld M := fun {b a u f M} hu hf h1 h2 hM => by
    have h7 : constantCoeff (∏ v, u v) ≠ 0 := by rw [map_prod]; simp [hu]
    rw [G.trace_formula hu hf h1 h2, ← hM, ld_mul (by rw [hP hu hf hM]; exact one_ne_zero) h7]; ring
  have h8 := (h6 hu hf h1 h2 hM).trans ((congrArg (fun M => (Fintype.card V : 𝓢) - ld M) hMM).trans (h6 hu' hf' h1' h2' hM').symm)
  have h9 := congrArg (coeff k) h8
  rw [map_sum, map_sum] at h9
  simpa only [h3, h3'] using h9

end IsoDos.Multigraph
