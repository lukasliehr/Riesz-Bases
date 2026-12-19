module

public import RieszBases.Necessity.Fiber
public import RieszBases.Toolkit.Families
public import RieszBases.RieszFamily

@[expose] public section

/-!
# A Riesz basis of characters gives the form bound

Let `K` be a Borel subset of the torus `𝕋^d` and `Λ ⊆ ℤ^d` such that the characters
`{mFourier n}_{n ∈ Λ}` form a Riesz basis of `L²(K)` with lower bound `α`. Then for every
trigonometric polynomial `P = a + b`, with `a` the part with frequencies in `Λ` and `b` the rest,
`|∫_K |P|² - ∫ |a|²| ≤ γ ∫ |P|²` with `γ = (1 + α)^{-1/2} < 1`. In the notation of `Hull.lean`,
the configuration of `Λ` lies in the hull `hullSet (fourierCoeffSet K) γ`
(`exists_formBound_of_isRieszFamily`).

The proof: `∫_K |P|² - ∫ |a|² = Re ⟪P, v⟫` with `v = 𝟙_K b - 𝟙_{Kᶜ} a`, and
`‖v‖² = ∫_K |b|² + ∫_{Kᶜ} |a|²`, where `∫_{Kᶜ} |a|² ≤ (1 - α) ∫ |a|²` by the lower Riesz bound
and `(1 + α) ∫_K |b|² ≤ ∫ |b|²` by the lower frame bound and Bessel's inequality.
-/

open MeasureTheory Filter Topology UnitAddTorus
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal

namespace RieszBases

noncomputable local instance instMeasureSpaceUnitAddCircleFormBound : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance instIsAddHaarMeasureUnitAddCircleFormBound :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance instIsProbabilityMeasureUnitAddCircleFormBound :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : ℕ}

/-! ### Forms in terms of trigonometric polynomials -/

theorem toepForm_fourierCoeffSet (K : Set (UnitAddTorus (Fin d)))
    (S : Finset (Fin d → ℤ)) (u : (Fin d → ℤ) → ℂ) :
    toepForm (fourierCoeffSet K) S u = ((∫ s in K, ‖trigPoly S u s‖ ^ 2 : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  simp_rw [normSq_trigPoly]
  rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ =>
    (integrable_continuous_torus' (mFourier (n - m)).continuous _).const_mul _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum _ fun n _ =>
    (integrable_continuous_torus' (mFourier (n - m)).continuous _).const_mul _]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_const_mul, fourierCoeffSet]

theorem diagForm_configOf (Λ : Set (Fin d → ℤ)) [DecidablePred (· ∈ Λ)]
    (S : Finset (Fin d → ℤ)) (u : (Fin d → ℤ) → ℂ) :
    diagForm (configOf Λ) S u = ((∫ s, ‖trigPoly (S.filter (· ∈ Λ)) u s‖ ^ 2 : ℝ) : ℂ) := by
  rw [integral_normSq_trigPoly, diagForm, Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases h : n ∈ Λ
  · rw [ite_eq_left (configOf_eq_true.2 h), ite_eq_left h]
    push_cast
    rfl
  · rw [ite_eq_right (fun h' => h (configOf_eq_true.1 h')), ite_eq_right h]
    simp

theorem trigPoly_filter_add (S : Finset (Fin d → ℤ)) (p : (Fin d → ℤ) → Prop) [DecidablePred p]
    (u : (Fin d → ℤ) → ℂ) (s : UnitAddTorus (Fin d)) :
    trigPoly S u s = trigPoly (S.filter p) u s + trigPoly (S.filter fun n => ¬ p n) u s :=
  (Finset.sum_filter_add_sum_filter_not S p _).symm

theorem integral_conj_trigPoly_mul_trigPoly_of_disjoint {S T : Finset (Fin d → ℤ)}
    (hST : Disjoint S T) (u w : (Fin d → ℤ) → ℂ) :
    ∫ s, conj (trigPoly S u s) * trigPoly T w s = 0 := by
  have e : ∀ s, conj (trigPoly S u s) * trigPoly T w s =
      ∑ m ∈ S, ∑ n ∈ T, conj (u m) * w n * mFourier (n - m) s := by
    intro s
    rw [trigPoly, trigPoly, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, ← conj_mFourier_mul]
    ring
  simp_rw [e]
  rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ =>
    (integrable_continuous_torus' (mFourier (n - m)).continuous _).const_mul _]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [integral_finsetSum _ fun n _ =>
    (integrable_continuous_torus' (mFourier (n - m)).continuous _).const_mul _]
  refine Finset.sum_eq_zero fun n hn => ?_
  have hnm : n - m ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    exact Finset.disjoint_left.1 hST hm (h ▸ hn)
  rw [integral_const_mul, integral_mFourier, ite_eq_right hnm, mul_zero]

theorem integral_trigPoly_mul_conj_mFourier_of_notMem {S : Finset (Fin d → ℤ)}
    {n : Fin d → ℤ} (hn : n ∉ S) (u : (Fin d → ℤ) → ℂ) :
    ∫ s, trigPoly S u s * conj (mFourier n s) = 0 := by
  have h := integral_conj_trigPoly_mul_trigPoly_of_disjoint (S := {n}) (T := S)
    (Finset.disjoint_singleton_left.2 hn) (fun _ => 1) u
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp [trigPoly, mul_comm]

theorem norm_sq_add_sub_eq (a b : ℂ) (k : Bool) :
    (if k then ‖a + b‖ ^ 2 else 0) - ‖a‖ ^ 2 =
      (conj (a + b) * (if k then b else -a)).re + (conj a * b).re := by
  cases k
  · simp only [Bool.false_eq_true, ite_false, zero_sub, mul_neg, Complex.neg_re, map_add,
      Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm,
      Complex.normSq_apply, Complex.add_im]
    ring
  · simp only [ite_true, map_add, Complex.add_re, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.sq_norm, Complex.normSq_apply, Complex.add_im]
    ring

theorem norm_trigPoly_le (S : Finset (Fin d → ℤ)) (u : (Fin d → ℤ) → ℂ)
    (s : UnitAddTorus (Fin d)) : ‖trigPoly S u s‖ ≤ ∑ n ∈ S, ‖u n‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, norm_mFourier_apply, mul_one]

theorem norm_sq_add_sub_eq' (a b : ℂ) (k : Prop) [Decidable k] :
    (if k then ‖a + b‖ ^ 2 else 0) - ‖a‖ ^ 2 =
      (conj (a + b) * (if k then b else -a)).re + (conj a * b).re := by
  by_cases hk : k
  · simp only [hk, ite_true, map_add, Complex.add_re, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.sq_norm, Complex.normSq_apply, Complex.add_im]
    ring
  · simp only [hk, ite_false, zero_sub, mul_neg, Complex.neg_re, map_add,
      Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm,
      Complex.normSq_apply, Complex.add_im]
    ring

theorem integrable_continuous_torus_real {g : UnitAddTorus (Fin d) → ℝ} (hg : Continuous g)
    (μ : Measure (UnitAddTorus (Fin d))) [IsFiniteMeasure μ] : Integrable g μ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

/-- **The form bound.** If the characters `{mFourier n}_{n ∈ Λ}` form a Riesz basis of `L²(K)`,
then the configuration of `Λ` satisfies the form bound for some `γ < 1`. -/
theorem exists_formBound_of_isRieszFamily {K : Set (UnitAddTorus (Fin d))} (hK : MeasurableSet K)
    {Λ : Set (Fin d → ℤ)}
    (h : IsRieszFamily (volume.restrict K) (fun n : Λ => ⇑(mFourier (n : Fin d → ℤ)))) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧ FormBound (fourierCoeffSet K) γ (configOf Λ) := by
  classical
  obtain ⟨-, E, hE, hD, α, β, hα, hαβ, hbd⟩ := (isRieszBasisLp_iff_isRieszFamily _ _).2 h
  have hlow : LowerRiesz E α := fun S c => (hbd S c).1
  have hup : UpperRiesz E β := fun S c => (hbd S c).2
  set δ : ℝ := 1 / (1 + α) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ < 1 := by rw [hδ, div_lt_one (by linarith)]; linarith
  have h1α : 1 - α ≤ δ := by rw [hδ, le_div_iff₀ (by linarith)]; nlinarith
  refine ⟨Real.sqrt δ, Real.sqrt_nonneg _, (Real.sqrt_lt' one_pos).2 (by simpa using hδ1), ?_⟩
  intro S u
  set Sa := S.filter (· ∈ Λ) with hSa
  set Sb := S.filter (fun n => ¬ n ∈ Λ) with hSb
  have hPab : ∀ s, trigPoly S u s = trigPoly Sa u s + trigPoly Sb u s :=
    fun s => trigPoly_filter_add S (· ∈ Λ) u s
  have hdisj : Disjoint Sa Sb := Finset.disjoint_filter_filter_not S S _
  have hPc := continuous_trigPoly S u
  have hac := continuous_trigPoly Sa u
  have hbc := continuous_trigPoly Sb u
  have hSaS : ∑ n ∈ Sa, ‖u n‖ ≤ ∑ n ∈ S, ‖u n‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ => norm_nonneg _
  have hSbS : ∑ n ∈ Sb, ‖u n‖ ≤ ∑ n ∈ S, ‖u n‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ => norm_nonneg _
  have hPi : Integrable (fun s => ‖trigPoly S u s‖ ^ 2) :=
    integrable_continuous_torus_real (hPc.norm.pow 2) _
  have hai : Integrable (fun s => ‖trigPoly Sa u s‖ ^ 2) :=
    integrable_continuous_torus_real (hac.norm.pow 2) _
  have hbi : Integrable (fun s => ‖trigPoly Sb u s‖ ^ 2) :=
    integrable_continuous_torus_real (hbc.norm.pow 2) _
  set A := ∫ s, ‖trigPoly Sa u s‖ ^ 2 with hA
  set B := ∫ s, ‖trigPoly Sb u s‖ ^ 2 with hB
  have hAs : A = ∑ n ∈ Sa, ‖u n‖ ^ 2 := integral_normSq_trigPoly Sa u
  have hBs : B = ∑ n ∈ Sb, ‖u n‖ ^ 2 := integral_normSq_trigPoly Sb u
  have hA0 : 0 ≤ A := integral_nonneg fun s => sq_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun s => sq_nonneg _
  have hAB : ∑ n ∈ S, ‖u n‖ ^ 2 = A + B := by
    rw [hAs, hBs, hSa, hSb, Finset.sum_filter_add_sum_filter_not]
  -- (R1) the lower Riesz bound for `a`
  have hR1 : α * A ≤ ∫ s in K, ‖trigPoly Sa u s‖ ^ 2 := by
    have h1 := (hbd (S.subtype (· ∈ Λ)) (fun n => u n)).1
    rw [norm_sum_smul_sq E _ hE] at h1
    have e1 : ∑ i ∈ S.subtype (· ∈ Λ), ‖u i‖ ^ 2 = A := by
      rw [hAs, hSa]
      exact Finset.sum_subtype_eq_sum_filter (fun n => ‖u n‖ ^ 2)
    have e2 : ∀ s, ∑ i ∈ S.subtype (· ∈ Λ), u i * mFourier (i : Fin d → ℤ) s =
        trigPoly Sa u s := by
      intro s
      rw [trigPoly, hSa]
      exact Finset.sum_subtype_eq_sum_filter (fun n => u n * mFourier n s)
    simp_rw [e1, e2] at h1
    exact h1
  -- (R2) the lower frame bound and Bessel's inequality for `b`
  have hR2 : (1 + α) * ∫ s in K, ‖trigPoly Sb u s‖ ^ 2 ≤ B := by
    have hbm : MemLp (trigPoly Sb u) 2 (volume.restrict K) :=
      MemLp.of_bound hbc.aestronglyMeasurable _ (ae_of_all _ (norm_trigPoly_le Sb u))
    set y := hbm.toLp (trigPoly Sb u) with hy
    have hy2 : ‖y‖ ^ 2 = ∫ s in K, ‖trigPoly Sb u s‖ ^ 2 := by
      rw [L2_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [hbm.coeFn_toLp] with s hs
      rw [hs]
    have hwm : MemLp (Kᶜ.indicator (trigPoly Sb u)) 2
        (volume : Measure (UnitAddTorus (Fin d))) := by
      refine MemLp.of_bound (hbc.measurable.indicator hK.compl).aestronglyMeasurable
        (∑ n ∈ Sb, ‖u n‖) (ae_of_all _ fun s => ?_)
      by_cases hs : s ∈ Kᶜ
      · rw [Set.indicator_of_mem hs]; exact norm_trigPoly_le Sb u s
      · rw [Set.indicator_of_notMem hs, norm_zero]
        exact Finset.sum_nonneg fun n _ => norm_nonneg _
    set w := hwm.toLp (Kᶜ.indicator (trigPoly Sb u)) with hw
    have hw2 : ‖w‖ ^ 2 = ∫ s in Kᶜ, ‖trigPoly Sb u s‖ ^ 2 := by
      rw [L2_norm_sq_eq_integral, ← integral_indicator hK.compl]
      refine integral_congr_ae ?_
      filter_upwards [hwm.coeFn_toLp] with s hs
      rw [hs]
      by_cases hsK : s ∈ Kᶜ
      · rw [Set.indicator_of_mem hsK, Set.indicator_of_mem hsK]
      · rw [Set.indicator_of_notMem hsK, Set.indicator_of_notMem hsK, norm_zero]
        norm_num
    have hframe := frame_lower hα hlow (hα.le.trans hαβ) hup hD y
    have horth : Orthonormal ℂ fun n : Λ =>
        (mFourierLp 2 (n : Fin d → ℤ) : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :=
      (orthonormal_mFourier (d := Fin d)).comp Subtype.val Subtype.val_injective
    have hbessel := horth.tsum_inner_products_le (x := w)
    have hterm : ∀ n : Λ, ‖⟪E n, y⟫_ℂ‖ ^ 2 = ‖⟪(mFourierLp 2 (n : Fin d → ℤ) :
        Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))), w⟫_ℂ‖ ^ 2 := by
      intro n
      have i1 : ⟪E n, y⟫_ℂ = ∫ s in K, trigPoly Sb u s * conj (mFourier (n : Fin d → ℤ) s) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hE n, hbm.coeFn_toLp] with s h1 h2
        rw [RCLike.inner_apply, h1, h2]
      have i2 : ⟪(mFourierLp 2 (n : Fin d → ℤ) :
          Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))), w⟫_ℂ =
          ∫ s in Kᶜ, trigPoly Sb u s * conj (mFourier (n : Fin d → ℤ) s) := by
        rw [L2.inner_def, ← integral_indicator hK.compl]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_mFourierLp 2 (n : Fin d → ℤ), hwm.coeFn_toLp] with s h1 h2
        rw [RCLike.inner_apply, h1, h2]
        by_cases hsK : s ∈ Kᶜ
        · rw [Set.indicator_of_mem hsK, Set.indicator_of_mem hsK]
        · rw [Set.indicator_of_notMem hsK, Set.indicator_of_notMem hsK, zero_mul]
      have hnb : (n : Fin d → ℤ) ∉ Sb := by
        rw [hSb, Finset.mem_filter, not_and, not_not]
        exact fun _ => n.2
      have i3 : (∫ s in K, trigPoly Sb u s * conj (mFourier (n : Fin d → ℤ) s)) +
          ∫ s in Kᶜ, trigPoly Sb u s * conj (mFourier (n : Fin d → ℤ) s) = 0 := by
        rw [integral_add_compl hK]
        · exact integral_trigPoly_mul_conj_mFourier_of_notMem hnb u
        · exact integrable_continuous_torus' (hbc.mul (Complex.continuous_conj.comp
            (mFourier _).continuous)) _
      rw [i1, i2, eq_neg_of_add_eq_zero_left i3, norm_neg]
    have hsum : ∑' n : Λ, ‖⟪E n, y⟫_ℂ‖ ^ 2 = ∑' n : Λ, ‖⟪(mFourierLp 2 (n : Fin d → ℤ) :
        Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))), w⟫_ℂ‖ ^ 2 := tsum_congr hterm
    have hsplit : (∫ s in K, ‖trigPoly Sb u s‖ ^ 2) + ∫ s in Kᶜ, ‖trigPoly Sb u s‖ ^ 2 = B :=
      integral_add_compl hK hbi
    rw [hy2, hsum] at hframe
    rw [hw2] at hbessel
    nlinarith
  -- the vector `v = 𝟙_K b - 𝟙_{Kᶜ} a`
  set v : UnitAddTorus (Fin d) → ℂ := fun s => if s ∈ K then trigPoly Sb u s else -trigPoly Sa u s
    with hv
  have hvm : Measurable v := Measurable.ite hK hbc.measurable hac.measurable.neg
  have hvbd : ∀ s, ‖v s‖ ≤ ∑ n ∈ S, ‖u n‖ := by
    intro s
    simp only [hv]
    split_ifs
    · exact (norm_trigPoly_le Sb u s).trans hSbS
    · rw [norm_neg]; exact (norm_trigPoly_le Sa u s).trans hSaS
  have hvL : MemLp v 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    MemLp.of_bound hvm.aestronglyMeasurable _ (ae_of_all _ hvbd)
  set vL := hvL.toLp v with hvLdef
  set PL : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
    ∑ n ∈ S, u n • mFourierLp 2 n with hPL
  have hPLae := coeFn_sum_mFourierLp S u
  have hPL2 : ‖PL‖ ^ 2 = A + B := by
    rw [L2_norm_sq_eq_integral, ← hAB, ← integral_normSq_trigPoly S u]
    refine integral_congr_ae ?_
    filter_upwards [hPLae] with s hs
    rw [hs]
  have hvL2 : ‖vL‖ ^ 2 = (∫ s in K, ‖trigPoly Sb u s‖ ^ 2) + ∫ s in Kᶜ, ‖trigPoly Sa u s‖ ^ 2 := by
    rw [L2_norm_sq_eq_integral, ← integral_piecewise hK hbi.integrableOn hai.integrableOn]
    refine integral_congr_ae ?_
    filter_upwards [hvL.coeFn_toLp] with s hs
    rw [hs]
    simp only [hv, Set.piecewise]
    split_ifs <;> simp
  have haK : (∫ s in K, ‖trigPoly Sa u s‖ ^ 2) + ∫ s in Kᶜ, ‖trigPoly Sa u s‖ ^ 2 = A :=
    integral_add_compl hK hai
  have hvbound : ‖vL‖ ^ 2 ≤ δ * (A + B) := by
    rw [hvL2]
    have e1 : ∫ s in Kᶜ, ‖trigPoly Sa u s‖ ^ 2 ≤ δ * A := by nlinarith
    have e2 : ∫ s in K, ‖trigPoly Sb u s‖ ^ 2 ≤ δ * B := by
      rw [hδ, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)]
      linarith
    linarith
  -- the key identity
  have hconjv : ∀ s, ‖conj (trigPoly S u s) * v s‖ ≤ (∑ n ∈ S, ‖u n‖) ^ 2 := by
    intro s
    rw [norm_mul, Complex.norm_conj, sq]
    exact mul_le_mul (norm_trigPoly_le S u s) (hvbd s) (norm_nonneg _)
      (Finset.sum_nonneg fun n _ => norm_nonneg _)
  have hi1 : Integrable (fun s => conj (trigPoly S u s) * v s) :=
    (integrable_const _).mono'
      ((Complex.continuous_conj.comp hPc).measurable.mul hvm).aestronglyMeasurable
      (ae_of_all _ hconjv)
  have hi2 : Integrable (fun s => conj (trigPoly Sa u s) * trigPoly Sb u s) :=
    integrable_continuous_torus' ((Complex.continuous_conj.comp hac).mul hbc) _
  have hkey : (∫ s in K, ‖trigPoly S u s‖ ^ 2) - A = (⟪PL, vL⟫_ℂ).re := by
    have hinner : ⟪PL, vL⟫_ℂ = ∫ s, conj (trigPoly S u s) * v s := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hPLae, hvL.coeFn_toLp] with s h1 h2
      rw [RCLike.inner_apply, h1, h2, mul_comm]
    have hcross : ∫ s, conj (trigPoly Sa u s) * trigPoly Sb u s = 0 :=
      integral_conj_trigPoly_mul_trigPoly_of_disjoint hdisj u u
    have hpt : ∀ s, (if s ∈ K then ‖trigPoly S u s‖ ^ 2 else 0) - ‖trigPoly Sa u s‖ ^ 2 =
        (conj (trigPoly S u s) * v s).re + (conj (trigPoly Sa u s) * trigPoly Sb u s).re := by
      intro s
      rw [hPab s]
      exact norm_sq_add_sub_eq' _ _ (s ∈ K)
    have hF : Integrable (fun s => if s ∈ K then ‖trigPoly S u s‖ ^ 2 else 0) := by
      refine (hPi.indicator hK).congr (ae_of_all _ fun s => ?_)
      by_cases hs : s ∈ K <;> simp [hs]
    have hlhs : (∫ s in K, ‖trigPoly S u s‖ ^ 2) - A =
        ∫ s, ((if s ∈ K then ‖trigPoly S u s‖ ^ 2 else 0) - ‖trigPoly Sa u s‖ ^ 2) := by
      rw [integral_sub hF hai, ← integral_indicator hK]
      congr 1
    have hi1' : Integrable (fun s => (conj (trigPoly S u s) * v s).re) := hi1.re
    have hi2' : Integrable (fun s => (conj (trigPoly Sa u s) * trigPoly Sb u s).re) := hi2.re
    have r1 : ∫ s, (conj (trigPoly S u s) * v s).re = (∫ s, conj (trigPoly S u s) * v s).re :=
      integral_re hi1
    have r2 : ∫ s, (conj (trigPoly Sa u s) * trigPoly Sb u s).re =
        (∫ s, conj (trigPoly Sa u s) * trigPoly Sb u s).re :=
      integral_re hi2
    rw [hlhs]
    simp_rw [hpt]
    rw [integral_add hi1' hi2', r1, r2, hcross, hinner, Complex.zero_re, add_zero]
  -- conclusion
  rw [toepForm_fourierCoeffSet K S u, diagForm_configOf Λ S u, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, hkey, hAB]
  have hPLn : ‖PL‖ = Real.sqrt (A + B) := by
    rw [← hPL2, Real.sqrt_sq (norm_nonneg _)]
  have hvLn : ‖vL‖ ≤ Real.sqrt (δ * (A + B)) := Real.le_sqrt_of_sq_le hvbound
  calc |(⟪PL, vL⟫_ℂ).re| ≤ ‖⟪PL, vL⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖PL‖ * ‖vL‖ := norm_inner_le_norm _ _
    _ ≤ Real.sqrt (A + B) * Real.sqrt (δ * (A + B)) := by
        rw [hPLn]; exact mul_le_mul_of_nonneg_left hvLn (Real.sqrt_nonneg _)
    _ = Real.sqrt δ * (A + B) := by
        rw [Real.sqrt_mul hδ0, ← mul_assoc, mul_comm (Real.sqrt (A + B)), mul_assoc,
          Real.mul_self_sqrt (by linarith)]

end RieszBases
