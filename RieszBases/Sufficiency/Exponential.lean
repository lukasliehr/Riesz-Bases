module

public import RieszBases.Sufficiency.Synthesis

@[expose] public section

/-!
# Taylor expansion of a columnwise exponential perturbation

An operator D on the space of synthesis operators realizes multiplication
of the i-th column by a phase exponent gᵢ. Then exp(D) realizes multiplication
by exp(gᵢ). We use the Banach algebra exponential on endomorphisms, so the
quadratic Taylor estimate holds in operator norm for the full family.
-/

open Filter Topology MeasureTheory Asymptotics
open scoped InnerProductSpace

namespace RieszBases.Multiscale

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- Factor the remainder when every first-order perturbation has order at
least k, with m strictly between the last linear and first quadratic orders. -/
theorem exp_remainder {D : ℝ → R} {m k : ℕ} (hm : m < k * 2)
    (hd0 : D 0 = 0) (hD : Tendsto D (𝓝 0) (𝓝 0)) (hk : D =O[𝓝 0] fun t : ℝ => t ^ k) :
    ∃ U : ℝ → R, ContinuousAt U 0 ∧ ∀ t : ℝ, t ≠ 0 →
      NormedSpace.exp (D t) = 1 + D t + t ^ m • U t := by
  let F : ℝ → R := fun t => NormedSpace.exp (D t) - (1 + D t)
  have he : F =O[𝓝 0] (fun t => ‖D t‖ ^ 2) := by
    have h := (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := R)).isBigO_sub_partialSum_pow 2
    simpa [F, Function.comp_def, FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
      NormedSpace.expSeries_apply_eq] using h.comp_tendsto hD
  have hp := he.trans (hk.norm_left.pow 2)
  have ho : F =o[𝓝 0] (fun t : ℝ => t ^ m) := by
    simp_rw [← pow_mul] at hp
    exact hp.trans_isLittleO (isLittleO_pow_pow hm)
  refine ⟨fun t => (t ^ m)⁻¹ • F t, ?_, ?_⟩
  · have h0 : F 0 = 0 := by simp [F, hd0]
    unfold ContinuousAt
    simp only [h0, smul_zero]
    exact ho.tendsto_inv_smul_nhds_zero
  · intro t ht
    unfold F
    rw [smul_inv_smul₀ (pow_ne_zero _ ht), add_comm, sub_add_cancel]

omit [CompleteSpace R] in
theorem polynomial_order {ι : Type*} [Fintype ι] (d : ι → ℕ) (X : ι → R) {k : ℕ}
    (hk : ∀ i, k ≤ d i) :
    (fun t : ℝ => ∑ i, t ^ d i • X i) =O[𝓝 0] (fun t : ℝ => t ^ k) := by
  have hb : ∀ i, (fun t : ℝ => t ^ d i • X i) =O[𝓝 0] (fun t : ℝ => t ^ k) := by
    intro i
    have hc : (fun t : ℝ => t ^ d i • X i) =O[𝓝 0] (fun t : ℝ => t ^ d i) := by
      refine isBigO_iff.mpr ⟨‖X i‖, Eventually.of_forall fun t => ?_⟩
      rw [norm_smul, mul_comm]
    rcases (hk i).eq_or_lt with he | he
    · rwa [he]
    · exact hc.trans (isLittleO_pow_pow he).isBigO
  rw [show (fun t : ℝ => ∑ i, t ^ d i • X i) = ∑ i, fun t : ℝ => t ^ d i • X i by
    funext t; simp only [Finset.sum_apply]]
  exact (IsBigO.sum (A := fun i (t : ℝ) => t ^ d i • X i) (s := Finset.univ) fun i _ => hb i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- An intertwining identity for a single column. No point evaluations
are taken on equivalence classes of square-integrable functions. -/
theorem exp_column (D : E →L[ℂ] E) (C : E →L[ℂ] Lp ℂ 2 μ) (g : X → ℂ)
    (h : ∀ x, C (D x) =ᵐ[μ] fun a => g a * C x a) (x : E) :
    C (NormedSpace.exp D x) =ᵐ[μ] fun a => Complex.exp (g a) * C x a := by
  have hp : ∀ n : ℕ, C ((D ^ n) x) =ᵐ[μ] fun a => (g a)^n * C x a := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      filter_upwards [h ((D ^ n) x), ih] with a ha hi
      rw [ha, hi, pow_succ' (g a), mul_assoc]
  let F := fun n : ℕ => (n.factorial : ℂ)⁻¹ • C ((D ^ n) x)
  have hf : HasSum F (C (NormedSpace.exp D x)) := by
    have hh := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) D).mapL
      (ContinuousLinearMap.apply ℂ E x)).mapL C
    simpa [F] using hh
  let S := fun n : ℕ => ∑ j ∈ Finset.range n, F j
  have hs : Tendsto S atTop (𝓝 (C (NormedSpace.exp D x))) := hf.tendsto_sum_nat
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hs).exists_seq_tendsto_ae
  have hterms : ∀ᵐ a ∂μ, ∀ n : ℕ, F n a = (n.factorial : ℂ)⁻¹ * g a ^ n * C x a := by
    rw [ae_all_iff]
    intro n
    filter_upwards [hp n, Lp.coeFn_smul ((n.factorial : ℂ)⁻¹) (C ((D ^ n) x))] with a ha hb
    unfold F
    rw [hb, Pi.smul_apply, smul_eq_mul, ha, mul_assoc]
  have hsums : ∀ᵐ a ∂μ, ∀ n : ℕ, S n a = ∑ j ∈ Finset.range n, F j a := by
    rw [ae_all_iff]
    intro n
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range n) F] with a ha
    simpa [S] using ha
  filter_upwards [hterms, hsums, hae] with a ha hb hc
  have hsum : HasSum (fun j : ℕ => (j.factorial : ℂ)⁻¹ * g a ^ j * C x a)
      (Complex.exp (g a) * C x a) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (g a)).mul_right _
  refine tendsto_nhds_unique hc ?_
  refine (hsum.tendsto_sum_nat.comp hns.tendsto_atTop).congr fun n => ?_
  simp only [Function.comp_apply, hb, ha]


/-- Every nonconstant perturbation has order strictly larger than 3^J. -/
theorem first_order {J : ℕ} (j : Fin J) :
    3 ^ J + 1 ≤ 2 * weight j.succ := by
  have hj : J - j.succ.val + 1 ≤ J := by simp only [Fin.val_succ]; have := j.isLt; omega
  have h := Nat.pow_le_pow_right (by decide : 0 < 3) hj
  rw [pow_succ] at h
  have : 0 < 3 ^ (J - j.succ.val) := by positivity
  unfold weight
  omega

variable {d : ℕ}
local notation:max "E^" n:max => EuclideanSpace ℝ (Fin n)

noncomputable def phase (v x : E^d) : ℂ :=
  2 * Real.pi * Complex.I * ⟪v,x⟫_ℝ

/-- Only the unperturbed family and finitely many first derivatives are
required. V and W are fixed coordinate changes on the synthesis side. -/
structure FirstOrder (K : Set (E^d)) where
  I : Type
  [dec : DecidableEq I]
  [count : Countable I]
  G : Type
  [normed : NormedAddCommGroup G]
  [space : NormedSpace ℂ G]
  [complete : CompleteSpace G]
  V : CoeffSpace I ≃L[ℂ] G
  W : G ≃L[ℂ] Lp ℂ 2 (volume.restrict K)
  J : ℕ
  P : Fin (J+1) → G →L[ℂ] G
  A : G →L[ℂ] G
  L : Fin J → (G →L[ℂ] G) →L[ℂ] (G →L[ℂ] G)
  blocks : Triangular P (Fin.cons A (fun j => L j A))
  ξ : I → E^d
  v : Fin J → I → E^d
  base : ∀ i, W (A (V (coeffUnit i))) =ᵐ[volume.restrict K] e (ξ i)
  linear : ∀ j i (B : G →L[ℂ] G), W ((L j B) (V (coeffUnit i))) =ᵐ[volume.restrict K]
    fun x => phase (v j i) x * W (B (V (coeffUnit i))) x

attribute [local instance] FirstOrder.dec FirstOrder.count FirstOrder.normed
  FirstOrder.space FirstOrder.complete

namespace FirstOrder

variable {K : Set (E^d)} (D : FirstOrder K)

noncomputable def column (i : D.I) : (D.G →L[ℂ] D.G) →L[ℂ] Lp ℂ 2 (volume.restrict K) :=
  D.W.toContinuousLinearMap.comp (ContinuousLinearMap.apply ℂ D.G (D.V (coeffUnit i)))

noncomputable def gen (t : ℝ) : (D.G →L[ℂ] D.G) →L[ℂ] (D.G →L[ℂ] D.G) :=
  ∑ j, t ^ (2 * weight j.succ) • D.L j

noncomputable def offset (t : ℝ) (i : D.I) : E^d :=
  ∑ j, t ^ (2 * weight j.succ) • D.v j i

theorem gen_column (t : ℝ) (i : D.I) (B : D.G →L[ℂ] D.G) :
    D.column i (D.gen t B) =ᵐ[volume.restrict K]
      fun x => phase (D.offset t i) x * D.column i B x := by
  let c := fun j : Fin D.J => t ^ (2 * weight j.succ)
  let F := fun j => c j • D.column i (D.L j B)
  have he : D.column i (D.gen t B) = ∑ j, F j := by
    simp only [gen, sum_apply, smul_apply, map_sum,
      F, c, ContinuousLinearMap.map_smul_of_tower]
  have hF : ∀ᵐ x ∂volume.restrict K, ∀ j, F j x =
      (c j : ℂ) * (phase (D.v j i) x * D.column i B x) := by
    rw [ae_all_iff]
    intro j
    have hl : D.column i (D.L j B) =ᵐ[volume.restrict K]
        fun x => phase (D.v j i) x * D.column i B x := D.linear j i B
    filter_upwards [hl, Lp.coeFn_smul (c j) (D.column i (D.L j B))] with x hx hs
    unfold F
    rw [hs, Pi.smul_apply, hx, Complex.real_smul]
  rw [he]
  filter_upwards [hF, Lp.coeFn_fun_finsetSum Finset.univ F] with x hx he'
  rw [he']
  simp only [hx, phase, offset, sum_inner, real_inner_smul_left,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul, c]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The expansion in an arbitrary Banach space of coefficients. Working
abstractly here also avoids nested type class searches on operator spaces. -/
theorem expand {J : ℕ} (L : Fin J → E →L[ℂ] E) (A : E) :
    ∃ U : ℝ → E, ContinuousAt U 0 ∧ ∀ t : ℝ, t ≠ 0 →
      ∀ (C : E →L[ℂ] Lp ℂ 2 μ) (g : X → ℂ),
        (∀ B, C ((∑ j, t ^ (2 * weight j.succ) • L j) B) =ᵐ[μ] fun x => g x * C B x) →
        C (A + (∑ j, t ^ (2 * weight j.succ) • L j A) + t ^ (2 * 3^J) • U t)
          =ᵐ[μ] fun x => Complex.exp (g x) * C A x := by
  let F := fun t : ℝ => ∑ j, t ^ (2 * weight j.succ) • L j
  have h0 : F 0 = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hl := lt_of_lt_of_le (Nat.succ_pos _) (first_order j)
    simp only [zero_pow hl.ne', zero_smul]
  have hc : Continuous F := by unfold F; fun_prop
  have ht := hc.tendsto 0
  rw [h0] at ht
  obtain ⟨R, hR, hgen⟩ := exp_remainder (m := 2 * 3^J) (k := 3^J + 1) (by omega) h0 ht
    (polynomial_order (fun j : Fin J => 2 * weight j.succ) L first_order)
  refine ⟨fun t => R t A, by fun_prop, ?_⟩
  intro t ht C g hg
  have h := exp_column (F t) C g hg A
  rw [hgen t ht] at h
  simpa only [F, add_apply, smul_apply, sum_apply, one_apply_eq_self] using h

include D in
/-- Construct the full Taylor data and its perturbed frequencies. -/
theorem expansion : Nonempty (Expansion K) := by
  obtain ⟨U, hU, hgen⟩ := expand (μ := volume.restrict K) D.L D.A
  refine ⟨{ I := D.I, G := D.G, V := D.V, W := D.W, J := D.J, P := D.P,
            B := Fin.cons D.A (fun j => D.L j D.A), blocks := D.blocks,
            m := 2 * 3^D.J, degree := le_rfl, U := U,
            cont := hU, freq := fun t i => D.ξ i + D.offset t i, columns := ?_ }⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  intro i
  have h := hgen t (ne_of_gt ht) (D.column i) (phase (D.offset t i)) (D.gen_column t i)
  have he : (∑ j : Fin (D.J + 1), t ^ (2 * weight j) •
      (Fin.cons D.A (fun j => D.L j D.A) : Fin (D.J+1) → D.G →L[ℂ] D.G) j) =
      D.A + ∑ j, t ^ (2 * weight j.succ) • D.L j D.A := by
    rw [Fin.sum_univ_succ]
    have hw : weight (0 : Fin (D.J+1)) = 0 := by simp [weight]
    simp [hw]
  rw [he]
  refine h.trans ?_
  have hb : D.column i D.A =ᵐ[volume.restrict K] e (D.ξ i) := D.base i
  filter_upwards [hb] with x hx
  rw [hx, phase, e, e, inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm]

end FirstOrder
end RieszBases.Multiscale
