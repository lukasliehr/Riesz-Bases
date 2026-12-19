module

public import RieszBases.Geometry.BrunnMinkowski

@[expose] public section

/-!
# Equality in the Brunn–Minkowski inequality

If `K`, `L` and `(1-θ) K + θ L` all have volume one, then in every direction `e` the section
functions of `K` and `L` are translates (`bm_step`, after a rotation `e ↦ e₀`). Comparing the
maxima and the means of `⟪e, ·⟫` gives `h_L(e) = h_K(e) + ⟪e, b_L - b_K⟫` for the support functions,
with the barycentres `b_K, b_L`; hence `L = K + (b_L - b_K)` (`bm_eq`).
-/

open MeasureTheory Set Filter Topology Metric
open scoped InnerProductSpace RealInnerProductSpace ENNReal Pointwise

namespace RieszBases

local notation "E^" n => EuclideanSpace ℝ (Fin n)

/-! ### Support functions determine compact convex sets -/

/-- The support function `h_A(e) = sup_{x ∈ A} ⟪e, x⟫`. -/
noncomputable def suppFun {N : ℕ} (A : Set (E^N)) (e : E^N) : ℝ := sSup ((fun x => ⟪e, x⟫) '' A)

theorem le_suppFun {N : ℕ} {A : Set (E^N)} (hA : IsCompact A) (e : E^N) {x : E^N} (hx : x ∈ A) :
    ⟪e, x⟫ ≤ suppFun A e :=
  le_csSup ((hA.image (continuous_const.inner continuous_id)).bddAbove) ⟨x, hx, rfl⟩

theorem suppFun_le {N : ℕ} {A : Set (E^N)} (hne : A.Nonempty) (e : E^N) {c : ℝ}
    (h : ∀ x ∈ A, ⟪e, x⟫ ≤ c) : suppFun A e ≤ c :=
  csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

/-- If the support function of `A` is at most that of the closed convex set `B` in every unit
direction, then `A ⊆ B`. -/
theorem subset_of_suppFun_le {N : ℕ} {A B : Set (E^N)} (hA : IsCompact A) (hB : IsClosed B)
    (hBc : Convex ℝ B) (hBne : B.Nonempty)
    (h : ∀ e : E^N, ‖e‖ = 1 → suppFun A e ≤ suppFun B e) : A ⊆ B := by
  intro x hx
  by_contra hxB
  obtain ⟨f, u, hfB, hfx⟩ := geometric_hahn_banach_closed_point hBc hB hxB
  set v := (InnerProductSpace.toDual ℝ (E^N)).symm f with hv
  have hfv : ∀ y, f y = ⟪v, y⟫ := fun y => by
    rw [hv, InnerProductSpace.toDual_symm_apply]
  have hv0 : v ≠ 0 := by
    intro h0
    obtain ⟨b, hb⟩ := hBne
    have h1 := hfB b hb
    rw [hfv, h0, inner_zero_left] at h1 hfx
    linarith
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set e := ‖v‖⁻¹ • v with he
  have he1 : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
  have hineq := h e he1
  have h1 : suppFun B e ≤ ‖v‖⁻¹ * u := by
    refine suppFun_le hBne e fun y hy => ?_
    rw [he, real_inner_smul_left, ← hfv]
    exact mul_le_mul_of_nonneg_left (hfB y hy).le (inv_nonneg.2 hvn.le)
  have h2 : ‖v‖⁻¹ * u < ⟪e, x⟫ := by
    rw [he, real_inner_smul_left, ← hfv]
    exact mul_lt_mul_of_pos_left hfx (inv_pos.2 hvn)
  have h3 := le_suppFun hA e hx
  linarith

theorem suppFun_translate {N : ℕ} {A : Set (E^N)} (hA : IsCompact A) (hne : A.Nonempty)
    (w e : E^N) : suppFun ((fun x => x + w) '' A) e = suppFun A e + ⟪e, w⟫ := by
  have hA' : IsCompact ((fun x => x + w) '' A) := hA.image (continuous_id.add continuous_const)
  refine le_antisymm (suppFun_le (hne.image _) e ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [inner_add_right]
    linarith [le_suppFun hA e hx]
  · have : suppFun A e ≤ suppFun ((fun x => x + w) '' A) e - ⟪e, w⟫ := by
      refine suppFun_le hne e fun x hx => ?_
      have := le_suppFun hA' e ⟨x, hx, rfl⟩
      rw [inner_add_right] at this
      linarith
    linarith

/-! ### Means and section functions -/

variable {m : ℕ}

theorem IsConvexBody.integrable_mul_secVol {S : Set (E^(m + 1))} (hS : IsConvexBody S) :
    Integrable fun s => s * secVol S s := by
  set B := (|botE S| + |topE S|) * (volume (tailE '' S)).toReal with hB
  have hbound : ∀ s, ‖s * secVol S s‖ ≤ (Icc (botE S) (topE S)).indicator (fun _ => B) s := by
    intro s
    by_cases hs : s ∈ Icc (botE S) (topE S)
    · rw [indicator_of_mem hs, norm_mul, Real.norm_of_nonneg (secVol_nonneg _ _)]
      refine mul_le_mul ?_ (secVol_le hS.1 s) (secVol_nonneg _ _) (by positivity)
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · have := abs_nonneg (topE S); have := neg_abs_le (botE S); linarith [hs.1]
      · have := abs_nonneg (botE S); have := le_abs_self (topE S); linarith [hs.2]
    · rw [indicator_of_notMem hs, hS.secVol_eq_zero hs, mul_zero, norm_zero]
  have hg : Integrable ((Icc (botE S) (topE S)).indicator fun _ => B) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  exact hg.mono' (measurable_id.mul (measurable_secVol hS.measurableSet)).aestronglyMeasurable
    (ae_of_all _ hbound)

/-- `∫_S x₀ = ∫ s · |S_s| ds` (Fubini). -/
theorem integral_coord0_eq {S : Set (E^(m + 1))} (hS : IsConvexBody S) :
    ∫ x in S, x 0 = ∫ s, s * secVol S s := by
  set g : (E^(m + 1)) → ℝ := S.indicator fun x => x 0 with hg
  have hgint : Integrable g :=
    (integrable_indicator_iff hS.measurableSet).2
      ((continuous_coord0.continuousOn).integrableOn_compact hS.1)
  have hmp := (measurePreserving_splitE (n := m)).symm
  have h1 : ∫ x, g x = ∫ p : ℝ × E^m, g (consE p.1 p.2) ∂(volume.prod volume) := by
    rw [← hmp.integral_comp' g]
    simp_rw [splitE_symm_apply]
  have hFint : Integrable (fun p : ℝ × E^m => g (consE p.1 p.2)) (volume.prod volume) := by
    have := hmp.integrable_comp_of_integrable hgint
    simpa [Function.comp_def, splitE_symm_apply] using this
  rw [← integral_indicator hS.measurableSet, h1, integral_prod _ hFint]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  have h2 : (fun y => g (consE s y)) = (sec S s).indicator fun _ => s := by
    funext y
    simp only [hg, indicator, sec, mem_ofPred_eq, consE_apply_zero]
    rfl
  simp only
  rw [h2, integral_indicator_const _ (measurableSet_sec hS.measurableSet s), smul_eq_mul,
    mul_comm, secVol, measureReal_def]

/-- If the section functions of `L` are those of `K` translated by `c`, the means differ by `c`. -/
theorem integral_mul_secVol_translate {K L : Set (E^(m + 1))} (hK : IsConvexBody K)
    (hL : IsConvexBody L) (hKv : volume.real K = 1) {c : ℝ} (h : BMTranslate K L c) :
    ∫ s, s * secVol L s = (∫ s, s * secVol K s) + c := by
  have hnull : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ botE K ∧ s ≠ topE K := by
    have h1 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ botE K := by
      rw [ae_iff]; simp only [ne_eq, not_not, ofPred_eq_eq_singleton]; exact measure_singleton _
    have h2 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ topE K := by
      rw [ae_iff]; simp only [ne_eq, not_not, ofPred_eq_eq_singleton]; exact measure_singleton _
    filter_upwards [h1, h2] with s a b using ⟨a, b⟩
  have hae : ∀ᵐ s ∂(volume : Measure ℝ), (s + c) * secVol L (s + c) = (s + c) * secVol K s := by
    filter_upwards [hnull] with s hs
    by_cases hs' : s ∈ Ioo (botE K) (topE K)
    · rw [h.sec s hs']
    · have hs'' : s ∉ Icc (botE K) (topE K) := fun hI =>
        hs' ⟨lt_of_le_of_ne hI.1 (Ne.symm hs.1), lt_of_le_of_ne hI.2 hs.2⟩
      have hsL : s + c ∉ Icc (botE L) (topE L) := by
        rw [h.bot, h.top]
        intro hI
        exact hs'' ⟨by linarith [hI.1], by linarith [hI.2]⟩
      rw [hK.secVol_eq_zero hs'', hL.secVol_eq_zero hsL]
  calc ∫ s, s * secVol L s = ∫ s, (s + c) * secVol L (s + c) :=
        (integral_add_right_eq_self (fun s => s * secVol L s) c).symm
    _ = ∫ s, (s + c) * secVol K s := integral_congr_ae hae
    _ = ∫ s, (s * secVol K s + c * secVol K s) := by
        congr 1; funext s; ring
    _ = (∫ s, s * secVol K s) + c * ∫ s, secVol K s := by
        rw [integral_add hK.integrable_mul_secVol (hK.integrable_secVol.const_mul c),
          integral_const_mul]
    _ = (∫ s, s * secVol K s) + c := by rw [hK.integral_secVol, hKv, mul_one]

/-! ### Rotations -/

theorem rot_coord0 {O : (E^(m + 1)) ≃ₗᵢ[ℝ] E^(m + 1)} {e : E^(m + 1)} (hO : O e = e0)
    (x : E^(m + 1)) : (O x) 0 = ⟪e, x⟫ := by
  rw [← inner_e0, ← hO, LinearIsometryEquiv.inner_map_map]

theorem topE_image_rot {O : (E^(m + 1)) ≃ₗᵢ[ℝ] E^(m + 1)} {e : E^(m + 1)} (hO : O e = e0)
    (K : Set (E^(m + 1))) : topE (O '' K) = suppFun K e := by
  rw [topE, suppFun, image_image]
  simp_rw [rot_coord0 hO]

theorem image_rot_combo (O : (E^(m + 1)) ≃ₗᵢ[ℝ] E^(m + 1)) (K L : Set (E^(m + 1))) (θ : ℝ) :
    O '' ((1 - θ) • K + θ • L) = (1 - θ) • (O '' K) + θ • (O '' L) := by
  rw [Set.image_add O]
  have hs : ∀ (a : ℝ) (A : Set (E^(m + 1))), O '' (a • A) = a • (O '' A) := by
    intro a A
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨O x, ⟨x, hx, rfl⟩, (O.map_smul a x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨a • x, ⟨x, hx, rfl⟩, O.map_smul a x⟩
  rw [hs, hs]

theorem volume_real_image_rot (O : (E^(m + 1)) ≃ₗᵢ[ℝ] E^(m + 1)) (S : Set (E^(m + 1))) :
    volume.real (O '' S) = volume.real S := by
  rw [measureReal_def, measureReal_def, volume_image_linearIsometryEquiv]

/-- The barycentre (unnormalized). -/
noncomputable def bary {N : ℕ} (S : Set (E^N)) : E^N := ∫ x in S, x

theorem integral_image_rot_coord0 {O : (E^(m + 1)) ≃ₗᵢ[ℝ] E^(m + 1)} {e : E^(m + 1)}
    (hO : O e = e0) {S : Set (E^(m + 1))} (hS : IsConvexBody S) :
    ∫ x in O '' S, x 0 = ⟪e, bary S⟫ := by
  rw [O.measurePreserving.setIntegral_image_emb O.toHomeomorph.measurableEmbedding]
  simp_rw [rot_coord0 hO]
  exact integral_inner (continuous_id.continuousOn.integrableOn_compact hS.1) e

/-- **Equality in Brunn–Minkowski**: if `K`, `L` and `(1-θ) K + θ L` have volume one, then
`L` is a translate of `K`. -/
theorem bm_eq (hm : 1 ≤ m) {K L : Set (E^(m + 1))} (hK : IsConvexBody K) (hL : IsConvexBody L)
    (hKv : volume.real K = 1) (hLv : volume.real L = 1) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (heq : volume.real ((1 - θ) • K + θ • L) = 1) :
    L = (fun x => x + (bary L - bary K)) '' K := by
  set w := bary L - bary K with hw
  have key : ∀ e : E^(m + 1), ‖e‖ = 1 → suppFun L e = suppFun K e + ⟪e, w⟫ := by
    intro e he
    set O := rotTo e with hOdef
    have hO : O e = e0 := rotTo_apply he
    have hK' := hK.image_isometry O
    have hL' := hL.image_isometry O
    have hK'v : volume.real (O '' K) = 1 := by rw [volume_real_image_rot, hKv]
    have hL'v : volume.real (O '' L) = 1 := by rw [volume_real_image_rot, hLv]
    have hM'v : volume.real ((1 - θ) • (O '' K) + θ • (O '' L)) = 1 := by
      rw [← image_rot_combo, volume_real_image_rot, heq]
    obtain ⟨c, hc⟩ := (bm_step hm (bm_ineq m hm) hK' hL' hK'v hL'v hθ0 hθ1).2 hM'v
    have htop := hc.top
    rw [topE_image_rot hO, topE_image_rot hO] at htop
    have hmean := integral_mul_secVol_translate hK' hL' hK'v hc
    rw [← integral_coord0_eq hK', ← integral_coord0_eq hL', integral_image_rot_coord0 hO hK,
      integral_image_rot_coord0 hO hL] at hmean
    rw [htop, hw, inner_sub_right, hmean]
    ring
  have hKw : IsCompact ((fun x => x + w) '' K) := hK.1.image (continuous_id.add continuous_const)
  have hKwc : Convex ℝ ((fun x => x + w) '' K) := by
    have : (fun x => x + w) '' K = K + {w} := by rw [add_singleton]
    rw [this]; exact hK.2.1.add (convex_singleton w)
  refine Subset.antisymm ?_ ?_
  · refine subset_of_suppFun_le hL.1 hKw.isClosed hKwc (hK.nonempty.image _) fun e he => ?_
    rw [suppFun_translate hK.1 hK.nonempty, key e he]
  · refine subset_of_suppFun_le hKw hL.1.isClosed hL.2.1 hL.nonempty fun e he => ?_
    rw [suppFun_translate hK.1 hK.nonempty, key e he]

end RieszBases
