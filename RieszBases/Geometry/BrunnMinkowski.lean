module

public import RieszBases.Geometry.ConvexBody
public import RieszBases.Geometry.Quantile

@[expose] public section

/-!
# The Brunn–Minkowski inequality

* `bm_one`: dimension one;
* `bm_step`: the inductive step for bodies of volume one, by sections in the direction `x₀` and the
  quantile transport, together with what equality forces: the section functions of `K` and `L`
  are translates of each other (`BMEqualityData`);
* `bm_ineq`: `|(1-θ)K + θL|^{1/N} ≥ (1-θ)|K|^{1/N} + θ|L|^{1/N}` for convex bodies.
-/

open MeasureTheory Set Filter Topology Metric intervalIntegral
open scoped InnerProductSpace RealInnerProductSpace ENNReal Pointwise

namespace RieszBases

local notation "E^" n => EuclideanSpace ℝ (Fin n)

/-- The Brunn–Minkowski inequality in dimension `N`. -/
def BMIneq (N : ℕ) : Prop :=
  ∀ K L : Set (E^N), IsConvexBody K → IsConvexBody L → ∀ θ : ℝ, 0 < θ → θ < 1 →
    (1 - θ) * volume.real K ^ (1 / N : ℝ) + θ * volume.real L ^ (1 / N : ℝ) ≤
      volume.real ((1 - θ) • K + θ • L) ^ (1 / N : ℝ)

/-! ### Section volumes -/

variable {n : ℕ}

/-- The volume of the section of `S` at height `s`. -/
noncomputable def secVol (S : Set (E^(n + 1))) (s : ℝ) : ℝ := (volume (sec S s)).toReal

theorem measurable_secVol {S : Set (E^(n + 1))} (hS : MeasurableSet S) : Measurable (secVol S) :=
  (measurable_volume_sec hS).ennreal_toReal

theorem secVol_nonneg (S : Set (E^(n + 1))) (s : ℝ) : 0 ≤ secVol S s := ENNReal.toReal_nonneg

theorem secVol_le {S : Set (E^(n + 1))} (hS : IsCompact S) (s : ℝ) :
    secVol S s ≤ (volume (tailE '' S)).toReal := by
  refine ENNReal.toReal_mono (hS.image continuous_tailE).measure_lt_top.ne (measure_mono ?_)
  intro y hy
  exact ⟨consE s y, hy, tailE_consE s y⟩

theorem volume_sec_ne_top {S : Set (E^(n + 1))} (hS : IsCompact S) (s : ℝ) :
    volume (sec S s) ≠ ∞ :=
  ne_top_of_le_ne_top (hS.image continuous_tailE).measure_lt_top.ne (measure_mono fun y hy =>
    ⟨consE s y, hy, tailE_consE s y⟩)

theorem ofReal_secVol {S : Set (E^(n + 1))} (hS : IsCompact S) (s : ℝ) :
    ENNReal.ofReal (secVol S s) = volume (sec S s) :=
  ENNReal.ofReal_toReal (volume_sec_ne_top hS s)

theorem volume_eq_lintegral_secVol {S : Set (E^(n + 1))} (hS : IsCompact S) :
    volume S = ∫⁻ s, ENNReal.ofReal (secVol S s) := by
  rw [volume_eq_lintegral_sec hS.isClosed.measurableSet]
  simp_rw [ofReal_secVol hS]

namespace IsConvexBody

variable {K : Set (E^(n + 1))}

theorem secVol_pos (hK : IsConvexBody K) {s : ℝ} (hs : s ∈ Ioo (botE K) (topE K)) :
    0 < secVol K s :=
  ENNReal.toReal_pos (hK.sec_isConvexBody hs).volume_pos.ne' (volume_sec_ne_top hK.1 s)

theorem secVol_eq_zero (hK : IsConvexBody K) {s : ℝ} (hs : s ∉ Icc (botE K) (topE K)) :
    secVol K s = 0 := by
  rw [secVol, hK.sec_eq_empty hs, measure_empty, ENNReal.toReal_zero]

theorem integrable_secVol (hK : IsConvexBody K) : Integrable (secVol K) := by
  have hbound : ∀ s, ‖secVol K s‖ ≤ (Icc (botE K) (topE K)).indicator
      (fun _ => (volume (tailE '' K)).toReal) s := by
    intro s
    by_cases hs : s ∈ Icc (botE K) (topE K)
    · rw [indicator_of_mem hs, Real.norm_of_nonneg (secVol_nonneg _ _)]
      exact secVol_le hK.1 s
    · rw [indicator_of_notMem hs, hK.secVol_eq_zero hs, norm_zero]
  have hg : Integrable ((Icc (botE K) (topE K)).indicator
      fun _ => (volume (tailE '' K)).toReal) := by
    refine (integrable_indicator_iff measurableSet_Icc).2 ?_
    exact integrableOn_const (by simp)
  exact hg.mono' (measurable_secVol hK.measurableSet).aestronglyMeasurable (ae_of_all _ hbound)

theorem integral_secVol (hK : IsConvexBody K) : ∫ s, secVol K s = volume.real K := by
  rw [measureReal_def, volume_eq_lintegral_secVol hK.1,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (secVol_nonneg K))
      (measurable_secVol hK.measurableSet).aestronglyMeasurable]

theorem intervalIntegral_secVol (hK : IsConvexBody K) :
    ∫ s in botE K..topE K, secVol K s = volume.real K := by
  rw [intervalIntegral.integral_of_le hK.botE_lt_topE.le, ← hK.integral_secVol,
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  have hnull : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ botE K := by
    rw [ae_iff]
    simp only [ne_eq, not_not, ofPred_eq_eq_singleton]
    exact measure_singleton _
  filter_upwards [hnull] with s hs
  by_cases h : s ∈ Ioc (botE K) (topE K)
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h, hK.secVol_eq_zero]
    rintro ⟨h1, h2⟩
    exact h ⟨lt_of_le_of_ne h1 (Ne.symm hs), h2⟩

end IsConvexBody

/-! ### Dimension one -/

theorem eq_consE_zero (x : E^(0 + 1)) : x = consE (x 0) 0 := by
  rw [← consE_tailE x]
  congr 1
  exact Subsingleton.elim _ _

theorem IsConvexBody.eq_slab_one {K : Set (E^(0 + 1))} (hK : IsConvexBody K) :
    K = {x | x 0 ∈ Icc (botE K) (topE K)} := by
  refine Subset.antisymm (fun x hx => ⟨hK.botE_le hx, hK.le_topE hx⟩) fun x hx => ?_
  obtain ⟨qa, hqa, hqa0⟩ := hK.exists_botE
  obtain ⟨qb, hqb, hqb0⟩ := hK.exists_topE
  have hlt := hK.botE_lt_topE
  set lam := (x 0 - botE K) / (topE K - botE K) with hlam
  have hden : 0 < topE K - botE K := by linarith
  have hl0 : 0 ≤ lam := div_nonneg (by linarith [hx.1]) hden.le
  have hl1 : lam ≤ 1 := (div_le_one hden).2 (by linarith [hx.2])
  have hmem := hK.2.1 hqa hqb (by linarith : 0 ≤ 1 - lam) hl0 (by ring)
  convert hmem using 1
  rw [eq_consE_zero x, eq_consE_zero ((1 - lam) • qa + lam • qb)]
  congr 1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hqa0, hqb0]
  rw [hlam]
  field_simp
  ring

theorem volume_univ_zero : volume (univ : Set (E^0)) = 1 := by
  rw [volume_euclideanSpace_eq_dirac]
  simp

theorem volume_slab_one (a b : ℝ) :
    volume {x : E^(0 + 1) | x 0 ∈ Icc a b} = volume (Icc a b) := by
  change volume ((fun x : E^(0 + 1) => x 0) ⁻¹' Icc a b) = _
  rw [volume_eq_lintegral_sec (measurableSet_Icc.preimage continuous_coord0.measurable)]
  rw [← lintegral_indicator_one measurableSet_Icc]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ Icc a b
  · rw [indicator_of_mem hs, Pi.one_apply]
    have : sec ((fun x : E^(0 + 1) => x 0) ⁻¹' Icc a b) s = univ := by
      ext y
      simp only [sec, mem_univ, iff_true]
      exact hs
    rw [this, volume_univ_zero]
  · rw [indicator_of_notMem hs]
    have : sec ((fun x : E^(0 + 1) => x 0) ⁻¹' Icc a b) s = ∅ := by
      ext y
      simp only [sec, mem_empty_iff_false, iff_false]
      exact hs
    rw [this, measure_empty]

/-- **Brunn–Minkowski in dimension one.** -/
theorem bm_one : BMIneq 1 := by
  intro K L hK hL θ hθ0 hθ1
  have hK' : IsConvexBody (K : Set (E^(0 + 1))) := hK
  have hL' : IsConvexBody (L : Set (E^(0 + 1))) := hL
  have hvK : volume.real K = topE K - botE K := by
    rw [measureReal_def]
    conv_lhs => rw [hK'.eq_slab_one]
    rw [volume_slab_one, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [hK'.botE_lt_topE])]
  have hvL : volume.real L = topE L - botE L := by
    rw [measureReal_def]
    conv_lhs => rw [hL'.eq_slab_one]
    rw [volume_slab_one, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [hL'.botE_lt_topE])]
  set a := (1 - θ) * botE K + θ * botE L with ha
  set b := (1 - θ) * topE K + θ * topE L with hb
  have hsub : {x : E^(0 + 1) | x 0 ∈ Icc a b} ⊆ (1 - θ) • K + θ • L := by
    intro x hx
    have hK1 := hK'.botE_lt_topE
    have hL1 := hL'.botE_lt_topE
    have hden : 0 < (1 - θ) * (topE K - botE K) + θ * (topE L - botE L) := by
      have : 0 < 1 - θ := by linarith
      positivity
    set lam := (x 0 - a) / ((1 - θ) * (topE K - botE K) + θ * (topE L - botE L)) with hlam
    have hx1 : a ≤ x 0 := hx.1
    have hx2 : x 0 ≤ b := hx.2
    have hl0 : 0 ≤ lam := div_nonneg (by linarith) hden.le
    have hl1 : lam ≤ 1 := (div_le_one hden).2 (by rw [ha, hb] at *; nlinarith)
    set s1 := botE K + lam * (topE K - botE K)
    set s2 := botE L + lam * (topE L - botE L)
    have hs1 : consE s1 0 ∈ K := by
      rw [hK'.eq_slab_one]
      refine ⟨?_, ?_⟩ <;> simp only [consE_apply_zero, s1] <;> nlinarith
    have hs2 : consE s2 0 ∈ L := by
      rw [hL'.eq_slab_one]
      refine ⟨?_, ?_⟩ <;> simp only [consE_apply_zero, s2] <;> nlinarith
    have hx' : x = (1 - θ) • consE s1 0 + θ • consE s2 0 := by
      rw [eq_consE_zero x, ← consE_smul, ← consE_smul, ← consE_add, smul_zero, smul_zero,
        add_zero]
      congr 1
      simp only [s1, s2]
      rw [hlam]
      field_simp
      ring
    rw [hx']
    exact add_mem_add (smul_mem_smul_set hs1) (smul_mem_smul_set hs2)
  have hM := hK.combo hL hθ1
  have hle : (1 - θ) * (topE K - botE K) + θ * (topE L - botE L) ≤
      volume.real ((1 - θ) • K + θ • L) := by
    have h1 := measure_mono (μ := volume) hsub
    rw [volume_slab_one, Real.volume_Icc] at h1
    rw [measureReal_def]
    calc (1 - θ) * (topE K - botE K) + θ * (topE L - botE L) = b - a := by rw [ha, hb]; ring
      _ = (ENNReal.ofReal (b - a)).toReal := (ENNReal.toReal_ofReal (by
          have := hK'.botE_lt_topE; have := hL'.botE_lt_topE
          have : 0 < 1 - θ := by linarith
          rw [ha, hb]; nlinarith)).symm
      _ ≤ _ := ENNReal.toReal_mono hM.volume_lt_top.ne h1
  simp only [Nat.cast_one, div_one, Real.rpow_one]
  rw [hvK, hvL]
  exact hle

/-! ### The inductive step -/

/-- Equality data: the section functions of `L` are the translates by `c` of those of `K`. -/
structure BMTranslate {m : ℕ} (K L : Set (E^(m + 1))) (c : ℝ) : Prop where
  bot : botE L = botE K + c
  top : topE L = topE K + c
  sec : ∀ s ∈ Ioo (botE K) (topE K), secVol L (s + c) = secVol K s

section Step

variable {m : ℕ}

theorem rpow_inv_pow_eq {x : ℝ} (hx : 0 ≤ x) (hm : 1 ≤ m) : (x ^ (1 / m : ℝ)) ^ m = x := by
  have hmpos : (m : ℝ) ≠ 0 := by have : (0 : ℝ) < m := by exact_mod_cast hm
                                 exact this.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div, inv_mul_cancel₀ hmpos, Real.rpow_one]

/-- `(1-θ) |A|^{1/m} + θ |B|^{1/m} ≤ |C|^{1/m}` for convex bodies `A, B` with
`(1-θ) A + θ B ⊆ C`, `C` compact. -/
theorem bm_subset (IH : BMIneq m) {A B C : Set (E^m)} (hA : IsConvexBody A) (hB : IsConvexBody B)
    (hC : IsCompact C) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hsub : (1 - θ) • A + θ • B ⊆ C) :
    (1 - θ) * volume.real A ^ (1 / m : ℝ) + θ * volume.real B ^ (1 / m : ℝ) ≤
      volume.real C ^ (1 / m : ℝ) :=
  (IH A B hA hB θ hθ0 hθ1).trans (Real.rpow_le_rpow measureReal_nonneg
    (measureReal_mono hsub hC.measure_lt_top.ne) (by positivity))

theorem IsConvexBody.secVol_concave (IH : BMIneq m) {K : Set (E^(m + 1))} (hK : IsConvexBody K) :
    ConcaveOn ℝ (Ioo (botE K) (topE K)) fun s => secVol K s ^ (1 / m : ℝ) := by
  refine ⟨convex_Ioo _ _, fun s hs s' hs' a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab; subst hab; simp
  rcases hb.eq_or_lt with rfl | hb'
  · rw [add_zero] at hab; subst hab; simp
  have ha1 : a = 1 - b := by linarith
  subst ha1
  have hb1 : b < 1 := by linarith
  have h := bm_subset IH (hK.sec_isConvexBody hs) (hK.sec_isConvexBody hs') (hK.sec_isCompact _)
    hb' hb1 (smul_sec_add_smul_sec_subset_self hK.2.1 hb'.le hb1.le s s')
  simpa [secVol, measureReal_def, smul_eq_mul] using h

theorem IsConvexBody.secVol_continuousOn (hm : 1 ≤ m) (IH : BMIneq m) {K : Set (E^(m + 1))}
    (hK : IsConvexBody K) : ContinuousOn (secVol K) (Ioo (botE K) (topE K)) := by
  have hc := (hK.secVol_concave IH).continuousOn isOpen_Ioo
  have : EqOn (secVol K) (fun s => (secVol K s ^ (1 / m : ℝ)) ^ m) (Ioo (botE K) (topE K)) :=
    fun s _ => (rpow_inv_pow_eq (secVol_nonneg K s) hm).symm
  exact (hc.pow m).congr this

theorem Ioo_endpoints_eq {a b c d : ℝ} (hab : a < b) (h : Ioo a b = Ioo c d) : a = c ∧ b = d := by
  have hne : (Ioo c d).Nonempty := h ▸ nonempty_Ioo.2 hab
  have hcd : c < d := nonempty_Ioo.1 hne
  constructor
  · rw [← csInf_Ioo hab, ← csInf_Ioo hcd, h]
  · rw [← csSup_Ioo hab, ← csSup_Ioo hcd, h]

/-- **The inductive step** of the Brunn–Minkowski inequality for bodies of volume one, together
with what equality forces. -/
theorem bm_step (hm : 1 ≤ m) (IH : BMIneq m) {K L : Set (E^(m + 1))}
    (hK : IsConvexBody K) (hL : IsConvexBody L) (hKv : volume.real K = 1)
    (hLv : volume.real L = 1) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    1 ≤ volume.real ((1 - θ) • K + θ • L) ∧
      (volume.real ((1 - θ) • K + θ • L) = 1 → ∃ c, BMTranslate K L c) := by
  set M := (1 - θ) • K + θ • L with hMdef
  have hM : IsConvexBody M := hK.combo hL hθ1
  have h1θ : 0 < 1 - θ := by linarith
  -- quantile functions
  obtain ⟨φK, hφKm, hφKs, hφKmono, hφKd, -⟩ := exists_quantile hK.botE_lt_topE
    (hK.secVol_continuousOn hm IH) (fun s hs => hK.secVol_pos hs)
    hK.integrable_secVol.intervalIntegrable (by rw [hK.intervalIntegral_secVol, hKv])
  obtain ⟨φL, hφLm, hφLs, hφLmono, hφLd, -⟩ := exists_quantile hL.botE_lt_topE
    (hL.secVol_continuousOn hm IH) (fun s hs => hL.secVol_pos hs)
    hL.integrable_secVol.intervalIntegrable (by rw [hL.intervalIntegral_secVol, hLv])
  set kt : ℝ → ℝ := fun t => secVol K (φK t) with hkt
  set lt : ℝ → ℝ := fun t => secVol L (φL t) with hlt
  have hkt0 : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < kt t := fun t ht => hK.secVol_pos (hφKm ht)
  have hlt0 : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < lt t := fun t ht => hL.secVol_pos (hφLm ht)
  set σ : ℝ → ℝ := fun t => (1 - θ) * φK t + θ * φL t with hσ
  set σ' : ℝ → ℝ := fun t => (1 - θ) * (kt t)⁻¹ + θ * (lt t)⁻¹ with hσ'
  have hσd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt σ (σ' t) t := fun t ht =>
    ((hφKd t ht).const_mul (1 - θ)).add ((hφLd t ht).const_mul θ)
  have hσpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < σ' t := fun t ht => by
    have := hkt0 t ht; have := hlt0 t ht; simp only [hσ']; positivity
  have hσmono : StrictMonoOn σ (Ioo 0 1) := fun t ht t' ht' h =>
    add_lt_add (mul_lt_mul_of_pos_left (hφKmono ht ht' h) h1θ)
      (mul_lt_mul_of_pos_left (hφLmono ht ht' h) hθ0)
  -- the integrand
  set G : ℝ → ℝ := fun t =>
    ((1 - θ) * kt t ^ (1 / m : ℝ) + θ * lt t ^ (1 / m : ℝ)) ^ m * ((1 - θ) / kt t + θ / lt t)
    with hG
  have hG1 : ∀ t ∈ Ioo (0 : ℝ) 1, 1 ≤ G t := fun t ht =>
    scalar_bm (hkt0 t ht) (hlt0 t ht) hθ0 hθ1 hm
  have hsecM : ∀ t ∈ Ioo (0 : ℝ) 1,
      ((1 - θ) * kt t ^ (1 / m : ℝ) + θ * lt t ^ (1 / m : ℝ)) ^ m ≤ secVol M (σ t) := by
    intro t ht
    have h := bm_subset IH (hK.sec_isConvexBody (hφKm ht)) (hL.sec_isConvexBody (hφLm ht))
      (hM.sec_isCompact (σ t)) hθ0 hθ1 (smul_sec_add_smul_sec_subset K L θ _ _)
    have h' : (1 - θ) * kt t ^ (1 / m : ℝ) + θ * lt t ^ (1 / m : ℝ) ≤
        secVol M (σ t) ^ (1 / m : ℝ) := by
      simpa only [secVol, measureReal_def, hkt, hlt] using h
    calc ((1 - θ) * kt t ^ (1 / m : ℝ) + θ * lt t ^ (1 / m : ℝ)) ^ m
        ≤ (secVol M (σ t) ^ (1 / m : ℝ)) ^ m :=
          pow_le_pow_left₀ (by have := hkt0 t ht; have := hlt0 t ht; positivity) h' m
      _ = secVol M (σ t) := rpow_inv_pow_eq (secVol_nonneg _ _) hm
  -- the integral chain
  have hchain : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (G t) ≤ volume M := by
    rw [volume_eq_lintegral_sec hM.measurableSet]
    calc ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (G t)
        ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal |σ' t| * volume (sec M (σ t)) := by
          refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
          rw [abs_of_pos (hσpos t ht), ← ofReal_secVol hM.1, ← ENNReal.ofReal_mul (hσpos t ht).le]
          refine ENNReal.ofReal_le_ofReal ?_
          have e : (1 - θ) / kt t + θ / lt t = σ' t := by simp only [hσ', div_eq_mul_inv]
          calc G t = ((1 - θ) * kt t ^ (1 / m : ℝ) + θ * lt t ^ (1 / m : ℝ)) ^ m * σ' t := by
                rw [← e]
            _ ≤ secVol M (σ t) * σ' t := mul_le_mul_of_nonneg_right (hsecM t ht) (hσpos t ht).le
            _ = σ' t * secVol M (σ t) := mul_comm _ _
      _ = ∫⁻ s in σ '' Ioo (0 : ℝ) 1, volume (sec M s) :=
          (lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
            (fun t ht => (hσd t ht).hasDerivWithinAt) hσmono.injOn
            (fun s => volume (sec M s))).symm
      _ ≤ ∫⁻ s, volume (sec M s) := setLIntegral_le_lintegral _ _
  have hone : ∫⁻ t in Ioo (0 : ℝ) 1, (1 : ℝ≥0∞) = 1 := by
    rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, one_mul]
  have hle1 : ∫⁻ t in Ioo (0 : ℝ) 1, (1 : ℝ≥0∞) ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (G t) :=
    setLIntegral_mono' measurableSet_Ioo fun t ht => by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hG1 t ht)
  have hMfin := hM.volume_lt_top.ne
  refine ⟨?_, fun heq => ?_⟩
  · rw [measureReal_def, ← ENNReal.toReal_one]
    refine ENNReal.toReal_mono hMfin ?_
    rw [← hone]
    exact hle1.trans hchain
  -- equality
  have hvM : volume M = 1 := by
    rw [← ENNReal.ofReal_toReal hMfin, ← measureReal_def, heq, ENNReal.ofReal_one]
  have hGcont : ContinuousOn G (Ioo 0 1) := by
    have hkc : ContinuousOn kt (Ioo 0 1) := (hK.secVol_continuousOn hm IH).comp
      (fun t ht => (hφKd t ht).continuousAt.continuousWithinAt) hφKm
    have hlc : ContinuousOn lt (Ioo 0 1) := (hL.secVol_continuousOn hm IH).comp
      (fun t ht => (hφLd t ht).continuousAt.continuousWithinAt) hφLm
    refine ContinuousOn.mul (ContinuousOn.pow (ContinuousOn.add (continuousOn_const.mul
      (hkc.rpow_const fun t ht => Or.inr (by positivity))) (continuousOn_const.mul
      (hlc.rpow_const fun t ht => Or.inr (by positivity)))) m) (ContinuousOn.add
      (continuousOn_const.div hkc fun t ht => (hkt0 t ht).ne')
      (continuousOn_const.div hlc fun t ht => (hlt0 t ht).ne'))
  have hae : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), (1 : ℝ≥0∞) = ENNReal.ofReal (G t) := by
    refine ae_eq_of_ae_le_of_lintegral_le ?_ (by rw [hone]; exact ENNReal.one_ne_top)
      (ENNReal.measurable_ofReal.comp_aemeasurable (hGcont.aemeasurable measurableSet_Ioo)) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hG1 t ht)
    · rw [hone, ← hvM]; exact hchain
  have hGeq : ∀ t ∈ Ioo (0 : ℝ) 1, G t = 1 := by
    intro t ht
    by_contra hne
    have hgt : 1 < G t := lt_of_le_of_ne (hG1 t ht) (Ne.symm hne)
    have hnhds : {u | 1 < G u} ∈ 𝓝[Ioo 0 1] t :=
      hGcont.continuousWithinAt ht |>.preimage_mem_nhdsWithin (Ioi_mem_nhds hgt)
    rw [mem_nhdsWithin] at hnhds
    obtain ⟨V, hV, htV, hVsub⟩ := hnhds
    have hpos : 0 < volume (V ∩ Ioo 0 1) :=
      (hV.inter isOpen_Ioo).measure_pos volume ⟨t, htV, ht⟩
    have hnull : volume (V ∩ Ioo 0 1) = 0 := by
      rw [ae_restrict_iff' measurableSet_Ioo] at hae
      rw [ae_iff] at hae
      refine measure_mono_null (fun u hu => ?_) hae
      simp only [mem_ofPred_eq, not_forall]
      refine ⟨hu.2, fun h => ?_⟩
      have h2 : 1 < G u := hVsub hu
      have h3 := congrArg ENNReal.toReal h
      rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (by linarith)] at h3
      linarith
    exact hpos.ne' hnull
  have hkl : ∀ t ∈ Ioo (0 : ℝ) 1, kt t = lt t := fun t ht =>
    scalar_bm_eq (hkt0 t ht) (hlt0 t ht) hθ0 hθ1 hm (hGeq t ht)
  -- `φL - φK` is constant
  have hconst : ∀ t ∈ Ioo (0 : ℝ) 1, φL t - φK t = φL (1 / 2) - φK (1 / 2) := by
    have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t => φL t - φK t) 0 t := by
      intro t ht
      have := (hφLd t ht).sub (hφKd t ht)
      rwa [show (secVol L (φL t))⁻¹ - (secVol K (φK t))⁻¹ = 0 by
        rw [show secVol L (φL t) = lt t from rfl, show secVol K (φK t) = kt t from rfl,
          hkl t ht, sub_self]] at this
    have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    intro t ht
    have key : ∀ u v, u ∈ Ioo (0 : ℝ) 1 → v ∈ Ioo (0 : ℝ) 1 → u < v →
        φL v - φK v = φL u - φK u := by
      intro u v hu hv huv
      have hcont : ContinuousOn (fun t => φL t - φK t) (Icc u v) := fun x hx =>
        (hd x ⟨lt_of_lt_of_le hu.1 hx.1, lt_of_le_of_lt hx.2 hv.2⟩).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (fun t => φL t - φK t) (fun _ => 0) huv
        hcont (fun x hx => hd x ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩)
      have : (φL v - φK v) - (φL u - φK u) = 0 := by
        have hne : v - u ≠ 0 := sub_ne_zero.2 huv.ne'
        field_simp at hc'
        linarith
      linarith
    rcases lt_trichotomy t (1 / 2) with h | h | h
    · exact (key t (1 / 2) ht hhalf h).symm
    · rw [h]
    · exact key (1 / 2) t hhalf ht h
  set c := φL (1 / 2) - φK (1 / 2) with hc
  have himK : φK '' Ioo 0 1 = Ioo (botE K) (topE K) :=
    Subset.antisymm (image_subset_iff.2 hφKm) hφKs
  have himL : φL '' Ioo 0 1 = Ioo (botE L) (topE L) :=
    Subset.antisymm (image_subset_iff.2 hφLm) hφLs
  have himL' : φL '' Ioo 0 1 = (fun s => s + c) '' (φK '' Ioo 0 1) := by
    rw [image_image]
    refine image_congr fun t ht => ?_
    have := hconst t ht
    linarith
  rw [himK, image_add_const_Ioo, himL] at himL'
  obtain ⟨hb, ht⟩ := Ioo_endpoints_eq hL.botE_lt_topE himL'
  refine ⟨c, ⟨hb, ht, fun s hs => ?_⟩⟩
  obtain ⟨t, ht, rfl⟩ := hφKs hs
  have h1 : φK t + c = φL t := by have := hconst t ht; linarith
  rw [h1]
  exact (hkl t ht).symm

end Step

/-! ### The inequality in every dimension -/

theorem volume_real_smul {N : ℕ} (r : ℝ) (A : Set (E^N)) :
    volume.real (r • A) = |r| ^ N * volume.real A := by
  rw [measureReal_def, Measure.addHaar_smul, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), measureReal_def, abs_pow]

theorem IsConvexBody.volume_real_pos {N : ℕ} {K : Set (E^N)} (hK : IsConvexBody K) :
    0 < volume.real K :=
  ENNReal.toReal_pos hK.volume_pos.ne' hK.volume_lt_top.ne

/-- **Brunn–Minkowski, inductive step**, by normalizing the volumes. -/
theorem bm_ineq_succ {m : ℕ} (hm : 1 ≤ m) (IH : BMIneq m) : BMIneq (m + 1) := by
  intro K L hK hL θ hθ0 hθ1
  have hN1 : 1 ≤ m + 1 := by omega
  set vK := volume.real K with hvKdef
  set vL := volume.real L with hvLdef
  have hvK : 0 < vK := hK.volume_real_pos
  have hvL : 0 < vL := hL.volume_real_pos
  set α := vK ^ (1 / ((m + 1 : ℕ) : ℝ)) with hαdef
  set β := vL ^ (1 / ((m + 1 : ℕ) : ℝ)) with hβdef
  have hα : 0 < α := Real.rpow_pos_of_pos hvK _
  have hβ : 0 < β := Real.rpow_pos_of_pos hvL _
  have hαN : α ^ (m + 1) = vK := rpow_inv_pow_eq hvK.le hN1
  have hβN : β ^ (m + 1) = vL := rpow_inv_pow_eq hvL.le hN1
  set K' := α⁻¹ • K with hK'def
  set L' := β⁻¹ • L with hL'def
  have hK' : IsConvexBody K' := hK.smul (inv_ne_zero hα.ne')
  have hL' : IsConvexBody L' := hL.smul (inv_ne_zero hβ.ne')
  have hK'v : volume.real K' = 1 := by
    rw [volume_real_smul, abs_inv, abs_of_pos hα, inv_pow, hαN, ← hvKdef, inv_mul_cancel₀ hvK.ne']
  have hL'v : volume.real L' = 1 := by
    rw [volume_real_smul, abs_inv, abs_of_pos hβ, inv_pow, hβN, ← hvLdef, inv_mul_cancel₀ hvL.ne']
  have h1θ : 0 < 1 - θ := by linarith
  set lam := (1 - θ) * α + θ * β with hlam
  have hlam0 : 0 < lam := by positivity
  set θ' := θ * β / lam with hθ'
  have hθ'0 : 0 < θ' := by positivity
  have hθ'1 : θ' < 1 := by
    rw [hθ', div_lt_one hlam0]
    have : 0 < (1 - θ) * α := by positivity
    linarith
  have e1 : lam * ((1 - θ') * α⁻¹) = 1 - θ := by
    rw [hθ']; field_simp; ring
  have e2 : lam * (θ' * β⁻¹) = θ := by
    rw [hθ']; field_simp
  have hset : (1 - θ) • K + θ • L = lam • ((1 - θ') • K' + θ' • L') := by
    rw [smul_add, hK'def, hL'def, smul_smul, smul_smul, smul_smul, smul_smul, mul_assoc,
      e1, mul_assoc, e2]
  have hstep := (bm_step hm IH hK' hL' hK'v hL'v hθ'0 hθ'1).1
  have hvol : lam ^ (m + 1) ≤ volume.real ((1 - θ) • K + θ • L) := by
    rw [hset, volume_real_smul, abs_of_pos hlam0]
    exact le_mul_of_one_le_right (by positivity) hstep
  calc (1 - θ) * vK ^ (1 / ((m + 1 : ℕ) : ℝ)) + θ * vL ^ (1 / ((m + 1 : ℕ) : ℝ)) = lam := rfl
    _ = (lam ^ (m + 1)) ^ (1 / ((m + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlam0.le, one_div, mul_inv_cancel₀
          (by positivity), Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hvol (by positivity)

/-- **The Brunn–Minkowski inequality** for convex bodies in `ℝ^N`, `N ≥ 1`. -/
theorem bm_ineq (N : ℕ) (hN : 1 ≤ N) : BMIneq N := by
  induction N, hN using Nat.le_induction with
  | base => exact bm_one
  | succ m hm ih => exact bm_ineq_succ hm ih

end RieszBases
