import IsoDos.Vanish
import IsoDos.Traces
import IsoDos.Induct
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.CharP.Algebra

/-!
# A derivation that kills all moments is zero
-/

open Finset

namespace IsoDos.Multigraph

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] (G : Multigraph V E)

local notation "𝓡" => MvPolynomial (V ⊕ E) ℝ

/-- Weights on darts with product `w e` on the two darts of `e`. -/
def cc {S : Type*} [One S] (w : E → S) (γ : E × Bool) : S := if γ.2 then w γ.1 else 1

omit [Fintype E] [DecidableEq E] in
theorem cc_mul {S : Type*} [CommRing S] (w : E → S) (γ : E × Bool) : cc w γ * cc w (rev γ) = w γ.1 := by
  obtain ⟨e, s⟩ := γ; cases s <;> simp [cc, rev]

/-- The moments of the density of states as polynomials in the potential and the squares of the weights. -/
noncomputable def mom (k : ℕ) : 𝓡 := ∑ v, G.walkMoment v (fun v => MvPolynomial.X (.inl v)) (cc fun e => MvPolynomial.X (.inr e)) k

theorem green_aux {F : Type*} [Field F] {g x c s : F} (hg : g ≠ 0) (hx : x ≠ 0) (h : g * (1 - x * c) = x * (1 + s)) : x⁻¹ - (1 + s) * g⁻¹ = c := by
  field_simp; linear_combination h

theorem weight_aux {F : Type*} [Field F] {f w g g' : F} (hg : g ≠ 0) (hg' : g' ≠ 0) (h : f * (1 + f) = w * g * g') : f * (1 + f) * g⁻¹ * g'⁻¹ = w := by
  rw [h]; field_simp

omit [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] in
theorem transcendental_X_inv : Transcendental 𝓡 (algebraMap (PowerSeries 𝓡) (FractionRing (PowerSeries 𝓡)) PowerSeries.X)⁻¹ := fun h => by
  rw [IsAlgebraic.inv_iff] at h
  have h1 : IsAlgebraic 𝓡 (PowerSeries.X : PowerSeries 𝓡) :=
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom 𝓡 (PowerSeries 𝓡) (FractionRing (PowerSeries 𝓡))) (IsFractionRing.injective _ _)).1 h
  obtain ⟨p, hp0, hp⟩ := h1
  have h2 : Polynomial.aeval (PowerSeries.X : PowerSeries 𝓡) = Polynomial.coeToPowerSeries.algHom (R := 𝓡) 𝓡 := Polynomial.algHom_ext (by simp)
  rw [h2] at hp
  refine hp0 (Polynomial.coe_injective _ ?_)
  simpa using hp

omit [DecidableEq E] in
/-- The identity at real points for the solutions of the equations of the Green's functions. -/
theorem real_identity {g : V → PowerSeries 𝓡} {f : E → PowerSeries 𝓡} (hg0 : ∀ v, g v ≠ 0)
    (h1 : ∀ v, g v * (1 - PowerSeries.X * PowerSeries.C (MvPolynomial.X (.inl v))) = PowerSeries.X * (1 + G.star f v))
    (h2 : ∀ e, f e * (1 + f e) = PowerSeries.C (MvPolynomial.X (.inr e)) * g (G.fst e) * g (G.snd e)) (B : V → 𝓡) (Γ : E → 𝓡)
    (h : ∑ v, PowerSeries.C (B v) * g v + ∑ e, PowerSeries.C (Γ e) * f e = 0)
    (z : ℝ) (x : V → ℝ) (y : E → ℝ) (hx : ∀ v, x v ≠ 0) :
    let θ : V ⊕ E → ℝ := Sum.elim (fun v => z - G.star y v / x v) fun e => y e ^ 2 / (x (G.fst e) * x (G.snd e))
    ∑ v, MvPolynomial.eval θ (B v) * x v + ∑ e, MvPolynomial.eval θ (Γ e) * y e = 0 := by
  let F := FractionRing (PowerSeries 𝓡)
  let ι : PowerSeries 𝓡 →+* F := algebraMap _ _
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  have hg : ∀ v, ι (g v) ≠ 0 := fun v => (map_ne_zero_iff ι hι).2 (hg0 v)
  have hX : ι PowerSeries.X ≠ 0 := (map_ne_zero_iff ι hι).2 PowerSeries.X_ne_zero
  have hC : ∀ P : 𝓡, algebraMap 𝓡 F P = ι (PowerSeries.C P) := fun P => IsScalarTower.algebraMap_apply 𝓡 (PowerSeries 𝓡) F P
  let r : Option (V ⊕ E) → F := fun o => o.elim (ι PowerSeries.X)⁻¹ (Sum.elim (fun v => (ι (g v))⁻¹) fun e => ι (f e))
  have hpar : ∀ i, G.par r i = algebraMap 𝓡 F (MvPolynomial.X i) := fun i => by
    rw [hC]
    cases i with
    | inl v =>
      change (ι PowerSeries.X)⁻¹ - (1 + G.star (fun e => ι (f e)) v) * (ι (g v))⁻¹ = _
      have := congrArg ι (h1 v)
      rw [map_mul, map_sub, map_one, map_mul, map_mul, map_add, map_one, G.map_star ι (map_zero ι) (map_add ι)] at this
      exact green_aux (hg v) hX this
    | inr e =>
      change ι (f e) * (1 + ι (f e)) * (ι (g (G.fst e)))⁻¹ * (ι (g (G.snd e)))⁻¹ = _
      have h3 := congrArg ι (h2 e)
      rw [map_mul, map_add, map_one, map_mul, map_mul] at h3
      exact weight_aux (hg _) (hg _) h3
  have hpar' : ∀ P : 𝓡, MvPolynomial.aeval (G.par r) P = ι (PowerSeries.C P) := fun P => by
    have h3 : MvPolynomial.aeval (fun i => algebraMap 𝓡 F (MvPolynomial.X i)) = IsScalarTower.toAlgHom ℝ 𝓡 F := MvPolynomial.algHom_ext fun i => by simp
    rw [← hC, show G.par r = fun i => algebraMap 𝓡 F (MvPolynomial.X i) from funext hpar, h3]; rfl
  refine G.real_identity_aux (algInd_option (F := F) transcendental_X_inv) (r := r) (fun v => inv_ne_zero (hg v)) rfl hpar B Γ ?_ z x y hx
  rw [← map_zero ι, ← h]
  simp only [hpar', map_add, map_sum, map_mul]
  congr 1
  exact sum_congr rfl fun v _ => by rw [show r (some (.inl v)) = (ι (g v))⁻¹ from rfl, inv_inv]

/-- The substitution of the squares of the weights. -/
noncomputable def sqs : 𝓡 →ₐ[ℝ] 𝓡 := MvPolynomial.aeval (Sum.elim (fun v => MvPolynomial.X (.inl v)) fun e => MvPolynomial.X (.inr e) ^ 2)

omit [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] in
theorem eval_sqs (b : V → ℝ) (a : E → ℝ) (P : 𝓡) : MvPolynomial.eval (Sum.elim b a) (sqs P) = MvPolynomial.eval (Sum.elim b fun e => a e ^ 2) P := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [sqs, MvPolynomial.aeval_C, MvPolynomial.eval_C]; exact MvPolynomial.eval_C r
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul]
    congr 1
    cases i <;> simp [sqs]

omit [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] in
theorem sqs_eq_zero {P : 𝓡} (h : sqs P = 0) : P = 0 := by
  refine MvPolynomial.funext_set (Sum.elim (fun _ => Set.univ) fun _ => Set.Ioi 0) (fun i => ?_) fun x hx => ?_
  · cases i with
    | inl v => exact Set.infinite_univ
    | inr e => exact Set.Ioi_infinite _
  · have h1 := eval_sqs (fun v => x (.inl v)) (fun e => Real.sqrt (x (.inr e))) P
    have h2 : (Sum.elim (fun v => x (.inl v)) fun e => Real.sqrt (x (.inr e)) ^ 2) = x := funext fun i => by
      cases i with
      | inl v => rfl
      | inr e =>
        have : 0 < x (.inr e) := by simpa using hx (.inr e) (Set.mem_univ _)
        exact Real.sq_sqrt this.le
    rw [h2, h, map_zero] at h1
    rw [← h1, map_zero]

/-- The relation holds only trivially. -/
theorem relation_trivial (hG : G.Connected) (hq : Fintype.card V + 1 ≤ Fintype.card E) (B : V → 𝓡) (Γ : E → 𝓡)
    (h : ∀ (z : ℝ) (x : V → ℝ) (y : E → ℝ), (∀ v, x v ≠ 0) →
      let θ : V ⊕ E → ℝ := Sum.elim (fun v => z - G.star y v / x v) fun e => y e ^ 2 / (x (G.fst e) * x (G.snd e))
      ∑ v, MvPolynomial.eval θ (B v) * x v + ∑ e, MvPolynomial.eval θ (Γ e) * y e = 0) : (∀ v, B v = 0) ∧ ∀ e, Γ e = 0 := by
  obtain ⟨P, hP0, hP⟩ := G.exists_inj hG hq
  have h1 := G.trace_eq_zero hG (fun v => sqs (B v)) (fun e => MvPolynomial.C (1 / 2) * MvPolynomial.X (.inr e) * sqs (Γ e)) fun z u a _ hu => by
    have h2 := h z (fun v => u v * u v) (fun e => a e * (u (G.fst e) * u (G.snd e))) fun v => mul_ne_zero (hu v) (hu v)
    intro θ
    have h3 : (Sum.elim (fun v => z - G.star (fun e => a e * (u (G.fst e) * u (G.snd e))) v / (u v * u v))
        fun e => (a e * (u (G.fst e) * u (G.snd e))) ^ 2 / (u (G.fst e) * u (G.fst e) * (u (G.snd e) * u (G.snd e)))) =
        (Sum.elim (fun v => z - (∑ e, a e * ((if G.fst e = v then u (G.snd e) else 0) + if G.snd e = v then u (G.fst e) else 0)) / u v) fun e => a e ^ 2 :
          V ⊕ E → ℝ) := by
      congr 1
      · funext v
        have h4 : G.star (fun e => a e * (u (G.fst e) * u (G.snd e))) v =
            u v * ∑ e, a e * ((if G.fst e = v then u (G.snd e) else 0) + if G.snd e = v then u (G.fst e) else 0) := by
          rw [star, mul_sum]
          refine sum_congr rfl fun e _ => ?_
          by_cases h5 : G.fst e = v <;> by_cases h6 : G.snd e = v <;> simp [h5, h6] <;> ring
        rw [h4, mul_div_mul_left _ _ (hu v)]
      · funext e
        have := hu (G.fst e)
        have := hu (G.snd e)
        field_simp
    simp only [h3] at h2
    rw [← h2]
    congr 1
    · exact sum_congr rfl fun v _ => by rw [eval_sqs]
    · refine sum_congr rfl fun e _ => ?_
      rw [map_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, eval_sqs]
      simp only [θ, Sum.elim_inr]; ring
  have h2 : ∀ b a, MvPolynomial.eval (Sum.elim b a) P ≠ 0 → (∀ v, MvPolynomial.eval (Sum.elim b a) (sqs (B v)) = 0) ∧
      ∀ e, MvPolynomial.eval (Sum.elim b a) (MvPolynomial.X (.inr e) * sqs (Γ e)) = 0 := fun b a hba => by
    have h3 := hP b a hba (fun v => MvPolynomial.eval (Sum.elim b a) (sqs (B v)))
      (fun e => MvPolynomial.eval (Sum.elim b a) (MvPolynomial.C (1 / 2) * MvPolynomial.X (.inr e) * sqs (Γ e))) fun s k => by
        have h4 := h1 b (tw s a) k
        have h5 : (fun e => tw s a e ^ 2) = fun e => a e ^ 2 := funext fun e => by
          rw [tw, mul_pow, sq (sg _), sg_mul_self, one_mul]
        have h6 : ∀ Q : 𝓡, MvPolynomial.eval (Sum.elim b (tw s a)) (sqs Q) = MvPolynomial.eval (Sum.elim b a) (sqs Q) := fun Q => by
          rw [eval_sqs, eval_sqs, h5]
        rw [← h4]
        congr 3
        · funext v; rw [h6]
        · funext e
          simp only [tw, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Sum.elim_inr]
          rw [h6]; ring
    refine ⟨fun v => congrFun h3.1 v, fun e => ?_⟩
    have := congrFun h3.2 e
    simp only [map_mul, MvPolynomial.eval_C, Pi.zero_apply] at this ⊢
    linarith
  have h3 : ∀ Q : 𝓡, (∀ b a, MvPolynomial.eval (Sum.elim b a) P ≠ 0 → MvPolynomial.eval (Sum.elim b a) Q = 0) → Q = 0 := fun Q hQ => by
    refine (mul_eq_zero.1 (MvPolynomial.funext (p := P * Q) (q := 0) fun x => ?_)).resolve_left hP0
    have hx : (Sum.elim (fun v => x (.inl v)) fun e => x (.inr e)) = x := funext fun i => by cases i <;> rfl
    rw [map_mul, map_zero]
    by_cases h4 : MvPolynomial.eval x P = 0
    · rw [h4, zero_mul]
    · have := hQ (fun v => x (.inl v)) (fun e => x (.inr e)) (by rwa [hx])
      rw [hx] at this
      rw [this, mul_zero]
  exact ⟨fun v => sqs_eq_zero (h3 _ fun b a hba => (h2 b a hba).1 v),
    fun e => sqs_eq_zero ((mul_eq_zero.1 (h3 _ fun b a hba => (h2 b a hba).2 e)).resolve_left (MvPolynomial.X_ne_zero _))⟩

/-- **A derivation that kills all moments is zero.** -/
theorem derivation_eq_zero (hG : G.Connected) (hq : Fintype.card V + 1 ≤ Fintype.card E) (D : Derivation ℝ (FractionRing 𝓡) (FractionRing 𝓡))
    (hD : ∀ k, D (algebraMap 𝓡 _ (G.mom k)) = 0) (x : FractionRing 𝓡) : D x = 0 := by
  let K := FractionRing 𝓡
  let j : 𝓡 →+* K := algebraMap _ _
  have hj : Function.Injective j := IsFractionRing.injective _ _
  obtain ⟨g, f, hg0, hf0, h1, h2, h3⟩ := G.exists_solution (fun v => (MvPolynomial.X (.inl v) : 𝓡)) fun e => MvPolynomial.X (.inr e)
  have h3' := h3 (cc fun e => MvPolynomial.X (.inr e)) (cc_mul _)
  have hw : ∀ e, j (MvPolynomial.X (.inr e)) ≠ 0 := fun e => (map_ne_zero_iff j hj).2 (MvPolynomial.X_ne_zero _)
  have : CharZero (FractionRing 𝓡) := charZero_of_injective_algebraMap (algebraMap ℝ (FractionRing 𝓡)).injective
  have hrel := G.relation D (b := fun v => j (MvPolynomial.X (.inl v))) hw (g := fun v => PowerSeries.map j (g v)) (f := fun e => PowerSeries.map j (f e))
    (fun v => by rw [PowerSeries.coeff_map, hg0, map_zero]) (fun e => by rw [PowerSeries.coeff_map, hf0, map_zero])
    (fun v => by
      have := congrArg (PowerSeries.map j) (h1 v)
      rw [← G.map_star (PowerSeries.map j) (map_zero _) (map_add _) f v]
      simpa [star] using this)
    (fun e => by simpa using congrArg (PowerSeries.map j) (h2 e))
    (fun n => by
      cases n with
      | zero => simp [hg0]
      | succ n =>
        rw [← hD n, mom]
        congr 1
        rw [map_sum]
        exact sum_congr rfl fun v _ => by rw [PowerSeries.coeff_map, h3'])
  obtain ⟨⟨d, hd⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors 𝓡)
    (Sum.elim (fun v => D (j (MvPolynomial.X (.inl v)))) fun e => D (j (MvPolynomial.X (.inr e))) / j (MvPolynomial.X (.inr e)))
  have hd0 : j d ≠ 0 := (map_ne_zero_iff j hj).2 (nonZeroDivisors.ne_zero hd)
  choose Q hQ using hint
  have hQ1 : ∀ v, j (Q (.inl v)) = j d * D (j (MvPolynomial.X (.inl v))) := fun v => by
    have := hQ (.inl v); rwa [Algebra.smul_def] at this
  have hQ2 : ∀ e, j (Q (.inr e)) = j d * (D (j (MvPolynomial.X (.inr e))) / j (MvPolynomial.X (.inr e))) := fun e => by
    have := hQ (.inr e); rwa [Algebra.smul_def] at this
  have hrel' : ∑ v, PowerSeries.C (Q (.inl v)) * g v + ∑ e, PowerSeries.C (Q (.inr e)) * f e = 0 := by
    apply PowerSeries.map_injective j hj
    rw [map_zero, ← mul_zero (PowerSeries.C (j d)), ← hrel]
    simp only [map_add, map_sum, map_mul, PowerSeries.map_C, hQ1, hQ2, mul_add, mul_sum, mul_assoc]
  have hg : ∀ v, g v ≠ 0 := fun v h => by
    have := congrArg (PowerSeries.coeff 1) (h1 v)
    rw [h, zero_mul, map_zero, show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul] at this
    rw [map_add, map_sum, sum_eq_zero fun e _ => by rw [map_add, apply_ite (PowerSeries.coeff 0), apply_ite (PowerSeries.coeff 0), hf0, map_zero, ite_self, ite_self, add_zero]] at this
    simp at this
  obtain ⟨hB, hΓ⟩ := G.relation_trivial hG hq (fun v => Q (.inl v)) (fun e => Q (.inr e)) fun z x y hx =>
    G.real_identity hg h1 h2 _ _ hrel' z x y hx
  have hD0 : ∀ i, D (j (MvPolynomial.X i)) = 0 := fun i => by
    cases i with
    | inl v =>
      have := hQ1 v
      rw [hB, map_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hd0
    | inr e =>
      have := hQ2 e
      rw [hΓ, map_zero] at this
      exact (div_eq_zero_iff.1 ((mul_eq_zero.1 this.symm).resolve_left hd0)).resolve_right (hw e)
  have hDR : ∀ P : 𝓡, D (j P) = 0 := fun P => by
    induction P using MvPolynomial.induction_on with
    | C r =>
      have : j (MvPolynomial.C r) = algebraMap ℝ K r := (IsScalarTower.algebraMap_apply ℝ 𝓡 K r).symm
      rw [this, D.map_algebraMap]
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p i hp => rw [map_mul, D.leibniz, hp, hD0, smul_zero, smul_zero, add_zero]
  obtain ⟨n, m, hm, rfl⟩ := IsFractionRing.div_surjective (A := 𝓡) x
  have hm0 : j m ≠ 0 := (map_ne_zero_iff j hj).2 (nonZeroDivisors.ne_zero hm)
  have h4 : D (j n / j m * j m) = 0 := by rw [div_mul_cancel₀ _ hm0, hDR]
  rw [D.leibniz, hDR, smul_zero, zero_add, smul_eq_mul] at h4
  exact (mul_eq_zero.1 h4).resolve_left hm0

end IsoDos.Multigraph
