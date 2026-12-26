import IsoDos.CycleFibre
import IsoDos.RankInduct
import IsoDos.Submanifold
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# The generic local dimension of the IsoDOS set

* `tree_dimension`: on a finite tree with `p` vertices the IsoDOS set is, near a generic parameter, a smooth submanifold of dimension `p - 1`.
* `cycle_dimension`: on a connected graph with one cycle of length `ℓ` it is, near a generic parameter, a smooth submanifold of dimension `ℓ - 1`.

For graphs with at least two independent cycles the IsoDOS set is generically finite; see `finite_isoDos`.
-/

open Finset Module
open scoped ContDiff

namespace IsoDos

/-- **Cayley–Hamilton.** If the first `card n` functionals vanish, then all of them vanish. -/
theorem trace_eq_zero_of_lt {n : Type*} [Fintype n] [DecidableEq n] {H K : Matrix n n ℝ} (h : ∀ k < Fintype.card n, Matrix.trace (H ^ k * K) = 0) (k : ℕ) :
    Matrix.trace (H ^ k * K) = 0 := by
  rw [Matrix.pow_eq_aeval_mod_charpoly, Polynomial.aeval_eq_sum_range, Matrix.sum_mul, Matrix.trace_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul]
  by_cases hi : i < Fintype.card n
  · rw [h i hi, smul_zero]
  · have h1 := Polynomial.degree_modByMonic_lt (Polynomial.X ^ k) (Matrix.charpoly_monic H)
    rw [Matrix.charpoly_degree_eq_dim] at h1
    rw [Polynomial.coeff_eq_zero_of_degree_lt (h1.trans_le (by exact_mod_cast not_lt.1 hi)), zero_smul]

namespace Multigraph

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] {G : Multigraph V E}

section gauge

variable (b : V → ℝ) (a : E → ℝ) (β : V → ℝ) (α : E → ℝ) (k : ℕ)

omit [Fintype E] [DecidableEq E] [DecidableEq V] [Fintype V] in
theorem prod_sg (C : Finset E) (s : E → Bool) : ∏ e ∈ C, sg (s e) = sgz (∑ e ∈ C, zs (s e)) := by
  classical
  induction C using Finset.induction_on with
  | empty => simp [sgz]
  | insert e C he ih => rw [prod_insert he, sum_insert he, ih, sgz_add, sgz_zs]

/-- Signs that come from the vertices. -/
theorem trace_of_mem {s : E → Bool} (h : (fun e => zs (s e)) ∈ LinearMap.range G.cob) :
    Matrix.trace (G.ham b (tw s a) ^ k * G.ham β (tw s α)) = Matrix.trace (G.ham b a ^ k * G.ham β α) := by
  obtain ⟨η, hη⟩ := h
  have h1 : ∀ a : E → ℝ, tw s a = fun e => sgz (G.cob η e) * a e := fun a => funext fun e => by rw [hη, sgz_zs]; rfl
  rw [h1, h1, gauge_trace]

/-- Signs that come from the vertices, up to a change of the sign at one edge. -/
theorem trace_of_mem_flip {s : E → Bool} {e₀ : E} (h : (fun e => zs (s e)) + Pi.single e₀ 1 ∈ LinearMap.range G.cob) :
    Matrix.trace (G.ham b (tw s a) ^ k * G.ham β (tw s α)) = Matrix.trace (G.ham b (tw (flip e₀) a) ^ k * G.ham β (tw (flip e₀) α)) := by
  obtain ⟨η, hη⟩ := h
  have h2 : ∀ e, sgz ((Pi.single e₀ 1 : E → ZMod 2) e) = sg (flip e₀ e) := fun e => by
    by_cases he : e = e₀
    · subst he; simp [sgz, flip, sg]
    · simp [he, sgz, flip, sg]
  have h1 : ∀ a : E → ℝ, tw s a = fun e => sgz (G.cob η e) * tw (flip e₀) a e := fun a => funext fun e => by
    rw [hη, Pi.add_apply, sgz_add, sgz_zs, h2, tw, tw]
    linear_combination (-(sg (s e) * a e)) * sg_mul_self (flip e₀ e)
  rw [h1, h1, gauge_trace]

variable {v : V} {C : Finset E} {e₀ : E}

theorem trace_cases (hG : G.Connected) (hq : Fintype.card E = Fintype.card V) (hC : G.Trail v v C) (he₀ : e₀ ∈ C) (s : E → Bool) :
    (∑ e ∈ C, zs (s e) = 0 ∧ Matrix.trace (G.ham b (tw s a) ^ k * G.ham β (tw s α)) = Matrix.trace (G.ham b a ^ k * G.ham β α)) ∨
    (∑ e ∈ C, zs (s e) = 1 ∧ Matrix.trace (G.ham b (tw s a) ^ k * G.ham β (tw s α)) =
      Matrix.trace (G.ham b (tw (flip e₀) a) ^ k * G.ham β (tw (flip e₀) α))) := by
  rcases zmod_cases (∑ e ∈ C, zs (s e)) with h | h
  · exact Or.inl ⟨h, trace_of_mem b a β α k ((mem_range_cob hG hq hC _).2 h)⟩
  · refine Or.inr ⟨h, trace_of_mem_flip b a β α k ((mem_range_cob hG hq hC _).2 ?_)⟩
    simp only [Pi.add_apply]
    rw [sum_add_distrib, h, sum_pi_single', ite_eq_left he₀, zmod_add_self]

/-- The first traces do not see the sign of the cycle. -/
theorem trace_flip (hG : G.Connected) (hq : Fintype.card E = Fintype.card V) (hC : G.Trail v v C) (he₀ : e₀ ∈ C) (hk : k + 1 < C.card) :
    Matrix.trace (G.ham b (tw (flip e₀) a) ^ k * G.ham β (tw (flip e₀) α)) = Matrix.trace (G.ham b a ^ k * G.ham β α) := by
  set p := Matrix.trace (G.ham b a ^ k * G.ham β α) with hp
  set m := Matrix.trace (G.ham b (tw (flip e₀) a) ^ k * G.ham β (tw (flip e₀) α)) with hm
  have h1 : (fun s => Matrix.trace (G.ham b (tw s a) ^ k * G.ham β (tw s α))) = fun s => (p + m) / 2 + (p - m) / 2 * ∏ e ∈ C, sg (s e) := funext fun s => by
    rw [prod_sg]
    rcases trace_cases b a β α k hG hq hC he₀ s with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2, h3, ← hp]; simp only [sgz, ite_true]; ring
    · rw [h2, h3, ← hm]; simp only [sgz, one_ne_zero, ite_false]; ring
  have h2 := G.deg_trace b a β α k C hk
  rw [h1, hat_add, hat_const ⟨e₀, he₀⟩, hat_mul, zero_add] at h2
  have h3 : hat C (fun s => ∏ e ∈ C, sg (s e)) = Fintype.card (E → Bool) := by
    rw [hat, sum_congr rfl fun s _ => (prod_mul_distrib (s := C) (f := fun e => sg (s e)) (g := fun e => sg (s e))).symm]
    simp
  have h4 : (0 : ℝ) < Fintype.card (E → Bool) := by exact_mod_cast Fintype.card_pos
  rw [h3] at h2
  have := (mul_eq_zero.1 h2).resolve_right h4.ne'
  linarith

end gauge

/-- A set that is given by traces of powers of signed matrices near `θ`. -/
theorem isSubmanifoldAt_of_traces {ι : Type*} [Fintype ι] (σ : ι → E → Bool) (κ : ι → ℕ) {θ : (V → ℝ) × (E → ℝ)} {d : ℕ}
    (hker : ∀ u : (V → ℝ) × (E → ℝ), (∀ i, Matrix.trace (G.ham θ.1 (tw (σ i) θ.2) ^ κ i * G.ham u.1 (tw (σ i) u.2)) = 0) → u ∈ G.kerS θ.1 θ.2)
    (hd : finrank ℝ (G.kerS θ.1 θ.2) ≤ d) (hcard : Fintype.card ι + d = Fintype.card V + Fintype.card E) (hpos : ∀ e, 0 < θ.2 e)
    {S : Set ((V → ℝ) × (E → ℝ))} (hS : ∀ θ' : (V → ℝ) × (E → ℝ), (∀ e, 0 < θ'.2 e) → (θ' ∈ S ↔
      ∀ i, Matrix.trace (G.ham θ'.1 (tw (σ i) θ'.2) ^ (κ i + 1)) = Matrix.trace (G.ham θ.1 (tw (σ i) θ.2) ^ (κ i + 1)))) :
    IsSubmanifoldAt S θ d := by
  let Φ : (V → ℝ) × (E → ℝ) → ι → ℝ := fun θ' i => Matrix.trace (G.ham θ'.1 (tw (σ i) θ'.2) ^ (κ i + 1))
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_pi.2 fun i => contDiff_trace_pow (fun j l => by
    simp only [ham_apply, tw]
    have hv : ∀ v : V, ContDiff ℝ ∞ fun u : (V → ℝ) × (E → ℝ) => u.1 v := fun v =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) v).comp (ContinuousLinearMap.fst ℝ (V → ℝ) (E → ℝ))).contDiff
    have he : ∀ e : E, ContDiff ℝ ∞ fun u : (V → ℝ) × (E → ℝ) => u.2 e := fun e =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E => ℝ) e).comp (ContinuousLinearMap.snd ℝ (V → ℝ) (E → ℝ))).contDiff
    refine ContDiff.add ?_ (ContDiff.sum fun e _ => (contDiff_const.mul (he e)).mul contDiff_const)
    by_cases h : j = l
    · simpa [h] using hv l
    · simpa [h] using contDiff_const) _
  have hD := (hΦ.differentiable (by simp)).differentiableAt (x := θ) |>.hasFDerivAt
  have hDu : ∀ u i, fderiv ℝ Φ θ u i = (κ i + 1) * Matrix.trace (G.ham θ.1 (tw (σ i) θ.2) ^ κ i * G.ham u.1 (tw (σ i) u.2)) := fun u i => by
    have h1 : HasDerivAt (fun t : ℝ => θ + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add θ
    have h2 : HasDerivAt (fun t : ℝ => Φ (θ + t • u)) (fderiv ℝ Φ θ u) 0 := by
      have h0 : HasFDerivAt Φ (fderiv ℝ Φ θ) (θ + (0 : ℝ) • u) := by rw [zero_smul, add_zero]; exact hD
      exact h0.comp_hasDerivAt (0 : ℝ) h1
    have h3 := hasDerivAt_pi.1 h2 i
    have h4 := hasDerivAt_trace_pow (A := fun t : ℝ => G.ham (θ + t • u).1 (tw (σ i) (θ + t • u).2)) (A' := G.ham u.1 (tw (σ i) u.2)) (t := 0) (fun j l => by
      have h5 : ∀ t : ℝ, G.ham (θ + t • u).1 (tw (σ i) (θ + t • u).2) j l = G.ham θ.1 (tw (σ i) θ.2) j l + t * G.ham u.1 (tw (σ i) u.2) j l := fun t => by
        rw [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, tw_add, tw_smul, ham_add, ham_smul]; rfl
      simp only [h5]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (G.ham u.1 (tw (σ i) u.2) j l)).const_add (G.ham θ.1 (tw (σ i) θ.2) j l)) (κ i)
    have h6 := h3.unique h4
    rw [zero_smul, add_zero] at h6
    exact h6
  refine isSubmanifoldAt_of_fibre (Φ := Φ) hΦ hD ?_ ?_ (U := {θ' | ∀ e, 0 < θ'.2 e}) ?_ hpos fun θ' hθ' => ?_
  · refine (Submodule.finrank_mono (t := G.kerS θ.1 θ.2) fun u hu => hker u fun i => ?_).trans hd
    have h1 : fderiv ℝ Φ θ u = 0 := hu
    have h2 := congrFun h1 i
    rw [hDu] at h2
    exact (mul_eq_zero.1 h2).resolve_left (by positivity)
  · rw [hcard, Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
  · simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun e => isOpen_lt continuous_const ((continuous_apply e).comp continuous_snd)
  · rw [hS θ' hθ']; exact funext_iff.symm

/-- **Trees.** Near a generic parameter the IsoDOS set of a finite tree with `p` vertices is a smooth submanifold of dimension `p - 1`. -/
theorem tree_dimension (hG : G.Connected) (hq : Fintype.card V = Fintype.card E + 1) :
    ∃ P : MvPolynomial (V ⊕ E) ℝ, P ≠ 0 ∧ ∀ θ : (V → ℝ) × (E → ℝ), (∀ e, 0 < θ.2 e) → MvPolynomial.eval (Sum.elim θ.1 θ.2) P ≠ 0 →
      IsSubmanifoldAt (G.isoDos θ) θ (Fintype.card V - 1) := by
  obtain ⟨b₀, a₀, h0⟩ := finrank_tree_aux (Fintype.card E) V E G hq hG hq
  obtain ⟨P, hP0, hP⟩ := G.kerS_generic h0
  refine ⟨P, hP0, fun θ hθ hPθ => ?_⟩
  have htw : ∀ a : E → ℝ, tw (fun _ => true) a = a := fun a => by funext e; simp [tw]
  refine isSubmanifoldAt_of_traces (ι := Fin (Fintype.card V)) (fun _ _ => true) (fun i => i) (fun u hu s k => ?_) ((hP _ _ hPθ).trans (by omega)) ?_ hθ
    fun θ' hθ' => ?_
  · rw [trace_of_mem θ.1 θ.2 u.1 u.2 k (LinearMap.range_eq_top.2 (cob_surjective hG hq) ▸ Submodule.mem_top)]
    exact trace_eq_zero_of_lt (fun k hk => by simpa only [htw] using hu ⟨k, hk⟩) k
  · rw [Fintype.card_fin]; omega
  · rw [mem_isoDos_tree hG hq, charpoly_eq_iff]
    simp only [htw]
    exact ⟨fun h i => h.2 _, fun h => ⟨hθ', trace_pow_congr fun k hk => h ⟨k, hk⟩⟩⟩

/-- **One cycle.** Near a generic parameter the IsoDOS set of a connected graph with one cycle of length `ℓ` is a smooth submanifold of dimension
`ℓ - 1`. -/
theorem cycle_dimension (hG : G.Connected) (hq : Fintype.card E = Fintype.card V) :
    ∃ P : MvPolynomial (V ⊕ E) ℝ, P ≠ 0 ∧ ∀ θ : (V → ℝ) × (E → ℝ), (∀ e, 0 < θ.2 e) → MvPolynomial.eval (Sum.elim θ.1 θ.2) P ≠ 0 →
      IsSubmanifoldAt (G.isoDos θ) θ (G.cycleLength - 1) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · have hE : IsEmpty E := Fintype.card_eq_zero_iff.1 (hq.trans (Fintype.card_eq_zero_iff.2 hV))
    refine ⟨1, one_ne_zero, fun θ hθ _ => ?_⟩
    have h0 : finrank ℝ (G.kerS θ.1 θ.2) ≤ 0 := by
      have : Subsingleton (G.kerS θ.1 θ.2) := ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩
      rw [finrank_zero_of_subsingleton]
    have h1 : G.cycleLength = 0 := by
      have : IsEmpty {e // (G.delete e).Connected} := ⟨fun e => hE.false e.1⟩
      exact Nat.card_of_isEmpty
    rw [h1]
    refine isSubmanifoldAt_of_traces (ι := Fin 0) (fun _ _ => true) (fun i => i) (fun u _ => ?_) h0 ?_ hθ fun θ' hθ' => ?_
    · rw [show u = 0 from Subsingleton.elim _ _]; exact Submodule.zero_mem _
    · simp [Fintype.card_eq_zero]
    · rw [show θ' = θ from Subsingleton.elim _ _]
      exact ⟨fun _ i => i.elim0, fun _ => ⟨hθ, fun _ _ => rfl⟩⟩
  obtain ⟨e₀, he₀⟩ := exists_delete_connected hG hq v₀
  obtain ⟨C, heC, hC⟩ := exists_trail_of_delete he₀
  have hl : G.cycleLength = C.card := by
    rw [cycleLength, ← Nat.card_congr (Equiv.subtypeEquivRight fun e => mem_cycle_iff hG hq hC e), Nat.card_eq_fintype_card, Fintype.card_coe]
  have hC1 : 0 < C.card := card_pos.2 ⟨e₀, heC⟩
  have hC2 : C.card ≤ Fintype.card V := hq ▸ card_le_univ C
  have hp1 : Fintype.card V = Fintype.card V - 1 + 1 := by omega
  obtain ⟨b₀, a₀, h0⟩ := finrank_cycle_aux (Fintype.card V - 1) V E G hp1 hG hq
  obtain ⟨P, hP0, hP⟩ := G.kerS_generic h0
  refine ⟨P, hP0, fun θ hθ hPθ => ?_⟩
  have htw : ∀ a : E → ℝ, tw (fun _ => true) a = a := fun a => by funext e; simp [tw]
  refine isSubmanifoldAt_of_traces (ι := Fin (Fintype.card V) ⊕ Fin (Fintype.card V + 1 - C.card)) (Sum.elim (fun _ _ => true) fun _ => flip e₀)
    (Sum.elim (fun i => i) fun i => C.card - 1 + i) (fun u hu s k => ?_) (hP _ _ hPθ) ?_ hθ fun θ' hθ' => ?_
  · have h1 : ∀ k < Fintype.card V, Matrix.trace (G.ham θ.1 θ.2 ^ k * G.ham u.1 u.2) = 0 := fun k hk => by
      simpa only [Sum.elim_inl, htw] using hu (.inl ⟨k, hk⟩)
    have h2 : ∀ k < Fintype.card V, Matrix.trace (G.ham θ.1 (tw (flip e₀) θ.2) ^ k * G.ham u.1 (tw (flip e₀) u.2)) = 0 := fun k hk => by
      by_cases hk' : k + 1 < C.card
      · rw [trace_flip _ _ _ _ k hG hq hC heC hk', h1 k hk]
      · have h3 := hu (.inr ⟨k + 1 - C.card, by omega⟩)
        simp only [Sum.elim_inr, show C.card - 1 + (k + 1 - C.card) = k by omega] at h3
        exact h3
    rcases trace_cases θ.1 θ.2 u.1 u.2 k hG hq hC heC s with ⟨-, h3⟩ | ⟨-, h3⟩
    · rw [h3]; exact trace_eq_zero_of_lt h1 k
    · rw [h3]; exact trace_eq_zero_of_lt h2 k
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hl]; omega
  · rw [mem_isoDos_cycle he₀ hq hθ, charpoly_eq_iff, charpoly_eq_iff]
    constructor
    · rintro ⟨-, h1, h2⟩ (i | i)
      · simpa only [Sum.elim_inl, htw] using h1 _
      · simpa only [Sum.elim_inr] using h2 _
    · intro h
      have h1 : ∀ k < Fintype.card V, Matrix.trace (G.ham θ'.1 θ'.2 ^ (k + 1)) = Matrix.trace (G.ham θ.1 θ.2 ^ (k + 1)) := fun k hk => by
        simpa only [Sum.elim_inl, htw] using h (.inl ⟨k, hk⟩)
      refine ⟨hθ', trace_pow_congr h1, trace_pow_congr fun k hk => ?_⟩
      by_cases hk' : k + 1 < C.card
      · rw [pow_succ, trace_flip _ _ _ _ k hG hq hC heC hk', ← pow_succ, h1 k hk, pow_succ, pow_succ, trace_flip _ _ _ _ k hG hq hC heC hk']
      · have h3 := h (.inr ⟨k + 1 - C.card, by omega⟩)
        simp only [Sum.elim_inr, show C.card - 1 + (k + 1 - C.card) = k by omega] at h3
        exact h3

omit [DecidableEq V] [DecidableEq E] in
/-- The complement of the zero set of a nonzero polynomial is open and dense. -/
theorem isOpen_dense_ne_zero {P : MvPolynomial (V ⊕ E) ℝ} (hP0 : P ≠ 0) :
    IsOpen {θ : (V → ℝ) × (E → ℝ) | MvPolynomial.eval (Sum.elim θ.1 θ.2) P ≠ 0} ∧
      Dense {θ : (V → ℝ) × (E → ℝ) | MvPolynomial.eval (Sum.elim θ.1 θ.2) P ≠ 0} := by
  have hc : Continuous fun θ : (V → ℝ) × (E → ℝ) => MvPolynomial.eval (Sum.elim θ.1 θ.2) P := by
    refine (MvPolynomial.continuous_eval P).comp (continuous_pi fun i => ?_)
    cases i with
    | inl v => exact (continuous_apply v).comp continuous_fst
    | inr e => exact (continuous_apply e).comp continuous_snd
  refine ⟨isOpen_ne_fun hc continuous_const, fun θ => Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  by_contra hcon
  push Not at hcon
  refine hP0 (MvPolynomial.funext_set (fun i => Set.Ioo (Sum.elim θ.1 θ.2 i - ε) (Sum.elim θ.1 θ.2 i + ε)) (fun i => Set.Ioo_infinite (by linarith)) fun x hx => ?_)
  have hx' : (Sum.elim (fun v => x (.inl v)) fun e => x (.inr e)) = x := funext fun i => by cases i <;> rfl
  rw [map_zero]
  by_contra h
  refine absurd (hcon (fun v => x (.inl v), fun e => x (.inr e)) (by rw [Set.mem_ofPred_eq, hx']; exact h)) (not_le.2 ?_)
  rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hε, dist_pi_lt_iff hε]
  refine ⟨fun v => ?_, fun e => ?_⟩
  · have := hx (.inl v) (Set.mem_univ _)
    rw [Real.dist_eq, abs_lt]
    simp only [Sum.elim_inl, Set.mem_Ioo] at this
    constructor <;> linarith
  · have := hx (.inr e) (Set.mem_univ _)
    rw [Real.dist_eq, abs_lt]
    simp only [Sum.elim_inr, Set.mem_Ioo] at this
    constructor <;> linarith

/-- For all parameters with positive weights in an open and dense set, the IsoDOS set of a tree is a smooth submanifold of dimension `p - 1` near the
parameter. -/
theorem generic_tree_dimension (hG : G.Connected) (hq : Fintype.card V = Fintype.card E + 1) :
    ∃ U : Set ((V → ℝ) × (E → ℝ)), IsOpen U ∧ Dense U ∧ ∀ θ ∈ U, (∀ e, 0 < θ.2 e) → IsSubmanifoldAt (G.isoDos θ) θ (Fintype.card V - 1) := by
  obtain ⟨P, hP0, hP⟩ := tree_dimension hG hq
  exact ⟨_, (isOpen_dense_ne_zero hP0).1, (isOpen_dense_ne_zero hP0).2, fun θ h1 h2 => hP θ h2 h1⟩

/-- For all parameters with positive weights in an open and dense set, the IsoDOS set of a connected graph with one cycle of length `ℓ` is a smooth
submanifold of dimension `ℓ - 1` near the parameter. -/
theorem generic_cycle_dimension (hG : G.Connected) (hq : Fintype.card E = Fintype.card V) :
    ∃ U : Set ((V → ℝ) × (E → ℝ)), IsOpen U ∧ Dense U ∧ ∀ θ ∈ U, (∀ e, 0 < θ.2 e) → IsSubmanifoldAt (G.isoDos θ) θ (G.cycleLength - 1) := by
  obtain ⟨P, hP0, hP⟩ := cycle_dimension hG hq
  exact ⟨_, (isOpen_dense_ne_zero hP0).1, (isOpen_dense_ne_zero hP0).2, fun θ h1 h2 => hP θ h2 h1⟩

end Multigraph

end IsoDos
