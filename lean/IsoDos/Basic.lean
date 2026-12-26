import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Finite multigraphs and their matrices

Loops and parallel edges are allowed. The two orientations of the edge `e` are the darts `(e, true)` and `(e, false)`.
-/

open Finset

namespace IsoDos

/-- A multigraph with vertex set `V` and edge set `E`. -/
structure Multigraph (V E : Type*) where
  /-- The first end of an edge. -/
  fst : E → V
  /-- The second end of an edge. -/
  snd : E → V

/-- The dart with the opposite orientation. -/
def rev {E : Type*} (γ : E × Bool) : E × Bool := (γ.1, !γ.2)

@[simp] theorem rev_rev {E : Type*} (γ : E × Bool) : rev (rev γ) = γ := by simp [rev]

@[simp] theorem rev_fst {E : Type*} (γ : E × Bool) : (rev γ).1 = γ.1 := rfl

theorem rev_ne {E : Type*} (γ : E × Bool) : rev γ ≠ γ := by
  obtain ⟨e, s⟩ := γ; cases s <;> simp [rev]

namespace Multigraph

variable {V E : Type*} (G : Multigraph V E)

/-- The vertex where a dart starts. -/
def src (γ : E × Bool) : V := if γ.2 then G.fst γ.1 else G.snd γ.1

/-- The vertex where a dart ends. -/
def tgt (γ : E × Bool) : V := if γ.2 then G.snd γ.1 else G.fst γ.1

@[simp] theorem src_true (e : E) : G.src (e, true) = G.fst e := rfl
@[simp] theorem src_false (e : E) : G.src (e, false) = G.snd e := rfl
@[simp] theorem tgt_true (e : E) : G.tgt (e, true) = G.snd e := rfl
@[simp] theorem tgt_false (e : E) : G.tgt (e, false) = G.fst e := rfl

@[simp] theorem src_rev (γ : E × Bool) : G.src (rev γ) = G.tgt γ := by
  obtain ⟨e, s⟩ := γ; cases s <;> rfl

@[simp] theorem tgt_rev (γ : E × Bool) : G.tgt (rev γ) = G.src γ := by
  obtain ⟨e, s⟩ := γ; cases s <;> rfl

/-- The edge `e` joins `u` and `v`. -/
def Joins (e : E) (u v : V) : Prop := (G.fst e = u ∧ G.snd e = v) ∨ (G.fst e = v ∧ G.snd e = u)

variable {G} in
theorem Joins.symm {e : E} {u v : V} (h : G.Joins e u v) : G.Joins e v u := Or.symm h

/-- Any two vertices are joined by a walk. -/
def Connected : Prop := ∀ u v, Relation.ReflTransGen (fun a b => ∃ e, G.Joins e a b) u v

section ham

variable [DecidableEq V] [Fintype E] {S : Type*} [CommRing S]

/-- The Jacobi matrix of `G` with potential `b` and edge weights `a`. A loop at `v` contributes `2 * a e` to the entry `(v, v)`. -/
def ham (b : V → S) (a : E → S) : Matrix V V S := Matrix.of fun i j =>
  (if i = j then b i else 0) + ∑ e, a e * ((if G.fst e = i ∧ G.snd e = j then 1 else 0) + (if G.snd e = i ∧ G.fst e = j then 1 else 0))

theorem ham_apply (b : V → S) (a : E → S) (i j : V) : G.ham b a i j =
    (if i = j then b i else 0) + ∑ e, a e * ((if G.fst e = i ∧ G.snd e = j then 1 else 0) + (if G.snd e = i ∧ G.fst e = j then 1 else 0)) := rfl

theorem ham_symm (b : V → S) (a : E → S) (i j : V) : G.ham b a i j = G.ham b a j i := by
  rw [ham_apply, ham_apply]
  congr 1
  · by_cases h : i = j
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
  · refine sum_congr rfl fun e _ => ?_
    rw [add_comm]
    simp only [and_comm]

theorem ham_transpose (b : V → S) (a : E → S) : (G.ham b a).transpose = G.ham b a := by
  ext i j; exact G.ham_symm b a j i

theorem ham_map {S' : Type*} [CommRing S'] (φ : S →+* S') (b : V → S) (a : E → S) :
    (G.ham b a).map φ = G.ham (fun v => φ (b v)) (fun e => φ (a e)) := by
  ext i j
  simp only [Matrix.map_apply, ham_apply, map_add, map_sum, map_mul, apply_ite φ, map_zero, map_one]

theorem ham_add (b b' : V → S) (a a' : E → S) : G.ham (b + b') (a + a') = G.ham b a + G.ham b' a' := by
  ext i j
  simp only [Matrix.add_apply, ham_apply, Pi.add_apply, add_mul, sum_add_distrib]
  by_cases h : i = j <;> simp [h] <;> ring

theorem ham_smul (r : S) (b : V → S) (a : E → S) : G.ham (r • b) (r • a) = r • G.ham b a := by
  ext i j
  simp only [Matrix.smul_apply, ham_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum, mul_assoc]
  by_cases h : i = j <;> simp [h]

variable [Fintype V]

/-- The bilinear form of the matrix. -/
theorem sum_ham (b : V → S) (a : E → S) (φ : V → V → S) : ∑ i, ∑ j, G.ham b a i j * φ i j =
    ∑ v, b v * φ v v + ∑ e, a e * (φ (G.fst e) (G.snd e) + φ (G.snd e) (G.fst e)) := by
  simp only [ham_apply, add_mul, sum_add_distrib, sum_mul]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    simp
  · simp only [mul_add, mul_assoc, add_mul, sum_add_distrib]
    congr 1
    · rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
      refine sum_congr rfl fun e _ => ?_
      simp [ite_and, ← mul_sum]
    · rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
      refine sum_congr rfl fun e _ => ?_
      simp [ite_and, ← mul_sum]

theorem ham_mulVec (b : V → S) (a : E → S) (u : V → S) (i : V) : (G.ham b a).mulVec u i =
    b i * u i + ∑ e, a e * ((if G.fst e = i then u (G.snd e) else 0) + if G.snd e = i then u (G.fst e) else 0) := by
  simp only [Matrix.mulVec, dotProduct, ham_apply, add_mul, sum_add_distrib, sum_mul]
  congr 1
  · simp
  · simp only [mul_add, mul_assoc, add_mul, sum_add_distrib]
    congr 1
    · rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      simp [ite_and, ← mul_sum]
    · rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      simp [ite_and, ← mul_sum]

end ham

end Multigraph

end IsoDos
