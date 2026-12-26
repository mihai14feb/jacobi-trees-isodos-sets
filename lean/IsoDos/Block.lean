import IsoDos.Resolvent
import IsoDos.Basic
import Mathlib.Algebra.BigOperators.Option

/-!
# Matrices with one more row, and the identity for the contraction of an edge
-/

open Finset PowerSeries

namespace IsoDos

section blk

variable {V S : Type*} [CommRing S]

/-- The symmetric matrix with corner `n`, border `h` and block `H`. -/
def blk (n : S) (h : V → S) (H : Matrix V V S) : Matrix (Option V) (Option V) S := Matrix.of fun p q => match p, q with
  | none, none => n
  | none, some v => h v
  | some v, none => h v
  | some u, some v => H u v

variable [Fintype V] [DecidableEq V]

/-- The resolvent applied to the border. -/
noncomputable def rvec (h : V → S) (H : Matrix V V S) (v : V) : S⟦X⟧ := ∑ u, res H v u * C (h u)

theorem rvec_eq (h : V → S) (H : Matrix V V S) (v : V) : rvec h H v = C (h v) + X * ∑ u, C (H v u) * rvec h H u := by
  have h1 : ∀ u, res H v u = (1 : Matrix V V S⟦X⟧) v u + X * ∑ l, C (H v l) * res H l u := fun u => by
    conv_lhs => rw [res_eq]
    simp [Matrix.mul_apply]
  simp only [rvec, h1, add_mul, sum_add_distrib]
  congr 1
  · simp [Matrix.one_apply]
  · simp only [mul_assoc, ← mul_sum, sum_mul]
    rw [sum_comm]
    simp only [mul_sum]

/-- `1 - X n - X² h · R h`. -/
noncomputable def qser (n : S) (h : V → S) (H : Matrix V V S) : S⟦X⟧ := 1 - X * C n - X ^ 2 * ∑ v, C (h v) * rvec h H v

theorem blk_res {n : S} {h : V → S} {H : Matrix V V S} (hH : H.transpose = H) :
    blk 1 (fun v => X * rvec h H v) (Matrix.of fun u v => qser n h H * res H u v + X ^ 2 * (rvec h H u * rvec h H v)) =
      qser n h H • res (blk n h H) := by
  refine eq_smul_res ?_
  have hr' : ∀ v, ∑ u, C (h u) * res H u v = rvec h H v := fun v => sum_congr rfl fun u _ => by rw [res_symm hH, mul_comm]
  have hres : ∀ u v, res H u v - X * ∑ l, C (H u l) * res H l v = (1 : Matrix V V S⟦X⟧) u v := fun u v => by
    conv_lhs => lhs; rw [res_eq]
    simp [Matrix.mul_apply]
  ext1 p q
  rw [one_sub, sub_mul, one_mul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_option, Matrix.smul_apply]
  simp only [smul_eq_mul]
  cases p with
  | none =>
    cases q with
    | none =>
      simp only [blk, Matrix.of_apply, Matrix.map_apply, Matrix.one_apply_eq, mul_one]
      have : ∑ v, C (h v) * (X * rvec h H v) = X * ∑ v, C (h v) * rvec h H v := by
        rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
      rw [this, qser]; ring
    | some v =>
      simp only [blk, Matrix.of_apply, Matrix.map_apply]
      rw [Matrix.one_apply_ne (by simp)]
      have : ∑ u, C (h u) * (qser n h H * res H u v + X ^ 2 * (rvec h H u * rvec h H v)) =
          qser n h H * rvec h H v + X ^ 2 * (∑ u, C (h u) * rvec h H u) * rvec h H v := by
        have e1 : ∀ u, C (h u) * (qser n h H * res H u v + X ^ 2 * (rvec h H u * rvec h H v)) =
            qser n h H * (C (h u) * res H u v) + X ^ 2 * (C (h u) * rvec h H u) * rvec h H v := fun u => by ring
        simp only [e1, sum_add_distrib, ← mul_sum, ← sum_mul, hr']
      rw [this, qser]; ring
  | some u =>
    cases q with
    | none =>
      simp only [blk, Matrix.of_apply, Matrix.map_apply]
      rw [Matrix.one_apply_ne (by simp)]
      have : ∑ v, C (H u v) * (X * rvec h H v) = X * ∑ v, C (H u v) * rvec h H v := by
        rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
      rw [this]
      linear_combination X * rvec_eq h H u
    | some v =>
      simp only [blk, Matrix.of_apply, Matrix.map_apply]
      have h1 : (1 : Matrix (Option V) (Option V) S⟦X⟧) (some u) (some v) = (1 : Matrix V V S⟦X⟧) u v := by simp [Matrix.one_apply]
      have : ∑ l, C (H u l) * (qser n h H * res H l v + X ^ 2 * (rvec h H l * rvec h H v)) =
          qser n h H * (∑ l, C (H u l) * res H l v) + X ^ 2 * (∑ l, C (H u l) * rvec h H l) * rvec h H v := by
        simp only [mul_add, sum_add_distrib, mul_sum, sum_mul]
        congr 1 <;> exact sum_congr rfl fun u _ => by ring
      rw [this, h1]
      linear_combination qser n h H * hres u v + X ^ 2 * rvec h H v * rvec_eq h H u

/-- The trace against a bordered matrix, in terms of the block. -/
theorem blk_trace {n : S} {h : V → S} {H : Matrix V V S} (hH : H.transpose = H) {n' : S} {k : V → S} {K : Matrix V V S}
    (h0 : ∀ j, Matrix.trace (blk n h H ^ j * blk n' k K) = 0) :
    C n' + 2 * X * ∑ v, C (k v) * rvec h H v + qser n h H * Matrix.trace (res H * K.map C) +
      X ^ 2 * ∑ u, ∑ v, C (K u v) * (rvec h H u * rvec h H v) = 0 := by
  have h1 : Matrix.trace ((qser n h H • res (blk n h H)) * (blk n' k K).map C) = 0 := by
    rw [Matrix.smul_mul, Matrix.trace_smul, trace_res_eq_zero h0, smul_zero]
  rw [← blk_res hH] at h1
  rw [← h1]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_option, blk, Matrix.of_apply, Matrix.map_apply, one_mul]
  have h2 : ∑ v, X * rvec h H v * C (k v) = X * ∑ v, C (k v) * rvec h H v := by
    rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
  have h3 : ∑ u, ∑ v, (qser n h H * res H u v + X ^ 2 * (rvec h H u * rvec h H v)) * C (K v u) =
      qser n h H * ∑ u, ∑ v, res H u v * C (K v u) + X ^ 2 * ∑ u, ∑ v, C (K u v) * (rvec h H u * rvec h H v) := by
    rw [sum_comm (f := fun u v => C (K u v) * (rvec h H u * rvec h H v))]
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
  rw [sum_add_distrib, h2, h3]
  ring

end blk

end IsoDos
