module

public import RieszBases.Geometry.Sections

@[expose] public section

/-!
# Convex bodies and their sections

* `IsConvexBody`: compact, convex, with nonempty interior;
* Minkowski combinations, scalings and translates of convex bodies are convex bodies;
* the range `[botE K, topE K]` of `x₀` on a convex body, and `sec_isConvexBody`: the section at a
  height strictly between `botE K` and `topE K` is a convex body in `ℝ^n`; sections outside the
  range are empty;
* `smul_sec_add_smul_sec_subset`: `(1 - θ) K_s + θ L_{s'} ⊆ ((1 - θ) K + θ L)_{(1-θ)s + θs'}`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped InnerProductSpace RealInnerProductSpace ENNReal Pointwise

namespace RieszBases

local notation "E^" n => EuclideanSpace ℝ (Fin n)

/-- A convex body: a compact convex set with nonempty interior. -/
def IsConvexBody {N : ℕ} (K : Set (E^N)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

namespace IsConvexBody

variable {N : ℕ} {K L : Set (E^N)}

theorem nonempty (hK : IsConvexBody K) : K.Nonempty := hK.2.2.mono interior_subset

theorem measurableSet (hK : IsConvexBody K) : MeasurableSet K := hK.1.isClosed.measurableSet

theorem volume_pos (hK : IsConvexBody K) : 0 < volume K :=
  (isOpen_interior.measure_pos volume hK.2.2).trans_le (measure_mono interior_subset)

theorem volume_lt_top (hK : IsConvexBody K) : volume K < ∞ := hK.1.measure_lt_top

theorem closure_interior (hK : IsConvexBody K) : closure (interior K) = K := by
  rw [hK.2.1.closure_interior_eq_closure_of_nonempty_interior hK.2.2, hK.1.isClosed.closure_eq]

theorem smul {r : ℝ} (hK : IsConvexBody K) (hr : r ≠ 0) : IsConvexBody (r • K) := by
  refine ⟨hK.1.smul r, hK.2.1.smul r, ?_⟩
  rw [interior_smul₀ hr]
  exact hK.2.2.smul_set

theorem image_isometry (hK : IsConvexBody K) (O : (E^N) ≃ₗᵢ[ℝ] E^N) : IsConvexBody (O '' K) := by
  refine ⟨hK.1.image O.continuous, hK.2.1.linear_image O.toLinearEquiv.toLinearMap, ?_⟩
  have h : interior (O.toHomeomorph '' K) = O.toHomeomorph '' interior K :=
    (O.toHomeomorph.image_interior K).symm
  have h2 : (O.toHomeomorph : (E^N) → E^N) = O := rfl
  rw [h2] at h
  rw [h]
  exact hK.2.2.image _

/-- Minkowski combinations of convex bodies are convex bodies. -/
theorem combo (hK : IsConvexBody K) (hL : IsConvexBody L) {θ : ℝ} (hθ1 : θ < 1) :
    IsConvexBody ((1 - θ) • K + θ • L) := by
  refine ⟨(hK.1.smul _).add (hL.1.smul _), (hK.2.1.smul _).add (hL.2.1.smul _), ?_⟩
  obtain ⟨p, hp⟩ := hK.2.2
  obtain ⟨q, hq⟩ := hL.nonempty
  have h1 : (1 - θ) ≠ 0 := by linarith
  have hopen : IsOpen ((1 - θ) • interior K + {θ • q}) :=
    (isOpen_interior.smul₀ h1).add_right
  have hsub : (1 - θ) • interior K + {θ • q} ⊆ (1 - θ) • K + θ • L :=
    add_subset_add (smul_set_mono interior_subset) (singleton_subset_iff.2 (smul_mem_smul_set hq))
  refine ⟨(1 - θ) • p + θ • q, interior_maximal hsub hopen ?_⟩
  exact add_mem_add (smul_mem_smul_set hp) rfl

end IsConvexBody

/-! ### Sections of convex bodies -/

variable {n : ℕ}

theorem continuous_coord0 : Continuous fun x : E^(n + 1) => x 0 := PiLp.continuous_apply 2 _ 0

/-- The minimum of `x₀` on `K`. -/
noncomputable def botE (K : Set (E^(n + 1))) : ℝ := sInf ((fun x : E^(n + 1) => x 0) '' K)

/-- The maximum of `x₀` on `K`. -/
noncomputable def topE (K : Set (E^(n + 1))) : ℝ := sSup ((fun x : E^(n + 1) => x 0) '' K)

namespace IsConvexBody

variable {K L : Set (E^(n + 1))}

theorem bddBelow_coord (hK : IsConvexBody K) : BddBelow ((fun x : E^(n + 1) => x 0) '' K) :=
  (hK.1.image continuous_coord0).bddBelow

theorem bddAbove_coord (hK : IsConvexBody K) : BddAbove ((fun x : E^(n + 1) => x 0) '' K) :=
  (hK.1.image continuous_coord0).bddAbove

theorem botE_le {x : E^(n + 1)} (hK : IsConvexBody K) (hx : x ∈ K) : botE K ≤ x 0 :=
  csInf_le hK.bddBelow_coord ⟨x, hx, rfl⟩

theorem le_topE {x : E^(n + 1)} (hK : IsConvexBody K) (hx : x ∈ K) : x 0 ≤ topE K :=
  le_csSup hK.bddAbove_coord ⟨x, hx, rfl⟩

theorem exists_botE (hK : IsConvexBody K) : ∃ x ∈ K, x 0 = botE K := by
  have := (hK.1.image continuous_coord0).sInf_mem (hK.nonempty.image _)
  obtain ⟨x, hx, h⟩ := this
  exact ⟨x, hx, h⟩

theorem exists_topE (hK : IsConvexBody K) : ∃ x ∈ K, x 0 = topE K := by
  have := (hK.1.image continuous_coord0).sSup_mem (hK.nonempty.image _)
  obtain ⟨x, hx, h⟩ := this
  exact ⟨x, hx, h⟩

/-- Every height strictly between `botE K` and `topE K` is attained in the interior. -/
theorem exists_interior_coord (hK : IsConvexBody K) {s : ℝ} (hs : s ∈ Ioo (botE K) (topE K)) :
    ∃ x ∈ interior K, x 0 = s := by
  obtain ⟨p, hp⟩ := hK.2.2
  have hpK := interior_subset hp
  obtain ⟨qa, hqa, hqa0⟩ := hK.exists_botE
  obtain ⟨qb, hqb, hqb0⟩ := hK.exists_topE
  have hcl : ∀ q ∈ K, ∀ lam : ℝ, 0 < lam → lam ≤ 1 → (1 - lam) • q + lam • p ∈ interior K := by
    intro q hq lam hl0 hl1
    rcases hl1.lt_or_eq with hl1 | hl1
    · refine hK.2.1.combo_closure_interior_mem_interior (by rw [hK.1.isClosed.closure_eq]; exact hq)
        hp (by linarith) hl0 (by ring)
    · rw [hl1, sub_self, zero_smul, one_smul, zero_add]; exact hp
  rcases le_or_gt s (p 0) with hsp | hsp
  · -- between `qa` and `p`
    have hden : 0 < p 0 - qa 0 := by
      rw [hqa0]; linarith [hs.1]
    set lam := (s - qa 0) / (p 0 - qa 0) with hlam
    have hl0 : 0 < lam := div_pos (by rw [hqa0]; linarith [hs.1]) hden
    have hl1 : lam ≤ 1 := (div_le_one hden).2 (by linarith)
    refine ⟨(1 - lam) • qa + lam • p, hcl qa hqa lam hl0 hl1, ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hlam]
    field_simp
    ring
  · -- between `p` and `qb`
    have hden : 0 < qb 0 - p 0 := by
      rw [hqb0]; linarith [hs.2]
    set lam := (qb 0 - s) / (qb 0 - p 0) with hlam
    have hl0 : 0 < lam := div_pos (by rw [hqb0]; linarith [hs.2]) hden
    have hl1 : lam ≤ 1 := (div_le_one hden).2 (by linarith)
    refine ⟨(1 - lam) • qb + lam • p, hcl qb hqb lam hl0 hl1, ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hlam]
    field_simp
    ring

theorem botE_lt_topE (hK : IsConvexBody K) : botE K < topE K := by
  obtain ⟨p, hp⟩ := hK.2.2
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
  have h1 : p + (r / 2) • e0 ∈ K := interior_subset (hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_e0,
      mul_one, Real.norm_of_nonneg (by positivity)]
    linarith))
  have h2 : p - (r / 2) • e0 ∈ K := interior_subset (hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, norm_e0,
      mul_one, Real.norm_of_nonneg (by positivity)]
    linarith))
  have a1 := hK.le_topE h1
  have a2 := hK.botE_le h2
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e0_apply_zero,
    mul_one] at a1 a2
  linarith

theorem sec_eq_empty (hK : IsConvexBody K) {s : ℝ} (hs : s ∉ Icc (botE K) (topE K)) :
    sec K s = ∅ := by
  refine eq_empty_of_forall_notMem fun y hy => hs ⟨?_, ?_⟩
  · have := hK.botE_le hy; rwa [consE_apply_zero] at this
  · have := hK.le_topE hy; rwa [consE_apply_zero] at this

theorem sec_eq_image (K : Set (E^(n + 1))) (s : ℝ) :
    sec K s = tailE '' (K ∩ {x | x 0 = s}) := by
  ext y
  constructor
  · intro hy
    exact ⟨consE s y, ⟨hy, consE_apply_zero s y⟩, tailE_consE s y⟩
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    show consE s (tailE x) ∈ K
    rw [← hx0, consE_tailE]
    exact hx

theorem sec_isCompact (hK : IsConvexBody K) (s : ℝ) : IsCompact (sec K s) := by
  rw [sec_eq_image]
  exact (hK.1.inter_right (isClosed_eq continuous_coord0 continuous_const)).image continuous_tailE

theorem sec_convex (hK : IsConvexBody K) (s : ℝ) : Convex ℝ (sec K s) := by
  intro y hy z hz a b ha hb hab
  show consE s (a • y + b • z) ∈ K
  have : consE s (a • y + b • z) = a • consE s y + b • consE s z := by
    rw [← consE_smul, ← consE_smul, ← consE_add, ← add_mul, hab, one_mul]
  rw [this]
  exact hK.2.1 hy hz ha hb hab

theorem sec_interior_nonempty (hK : IsConvexBody K) {s : ℝ} (hs : s ∈ Ioo (botE K) (topE K)) :
    (interior (sec K s)).Nonempty := by
  obtain ⟨x, hx, hx0⟩ := hK.exists_interior_coord hs
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  refine ⟨tailE x, mem_interior.2 ⟨Metric.ball (tailE x) r, fun y hy => ?_, isOpen_ball,
    mem_ball_self hr⟩⟩
  show consE s y ∈ K
  refine interior_subset (hball ?_)
  rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
  have h1 : consE s y - x = consE 0 (y - tailE x) := by
    refine ext_consE ?_ ?_
    · simp [hx0]
    · rw [tailE_consE]; rfl
  rw [h1]
  have h2 := norm_sq_eq_consE (consE 0 (y - tailE x))
  rw [consE_apply_zero, tailE_consE] at h2
  have h3 : ‖consE 0 (y - tailE x)‖ = ‖y - tailE x‖ := by
    rw [zero_pow two_ne_zero, zero_add] at h2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
  rw [h3]
  exact hy

theorem sec_isConvexBody (hK : IsConvexBody K) {s : ℝ} (hs : s ∈ Ioo (botE K) (topE K)) :
    IsConvexBody (sec K s) :=
  ⟨hK.sec_isCompact s, hK.sec_convex s, hK.sec_interior_nonempty hs⟩

end IsConvexBody

/-- **Sections of Minkowski combinations.** -/
theorem smul_sec_add_smul_sec_subset (K L : Set (E^(n + 1))) (θ s s' : ℝ) :
    (1 - θ) • sec K s + θ • sec L s' ⊆ sec ((1 - θ) • K + θ • L) ((1 - θ) * s + θ * s') := by
  rintro _ ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩
  show consE ((1 - θ) * s + θ * s') ((1 - θ) • y + θ • z) ∈ (1 - θ) • K + θ • L
  rw [consE_add, consE_smul, consE_smul]
  exact add_mem_add (smul_mem_smul_set hy) (smul_mem_smul_set hz)

/-- **Brunn's inclusion** for one convex set. -/
theorem smul_sec_add_smul_sec_subset_self {K : Set (E^(n + 1))} (hK : Convex ℝ K) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (s s' : ℝ) :
    (1 - θ) • sec K s + θ • sec K s' ⊆ sec K ((1 - θ) * s + θ * s') := by
  have h := (hK.add_smul (by linarith : (0 : ℝ) ≤ 1 - θ) hθ0).symm
  rw [show 1 - θ + θ = (1 : ℝ) by ring, one_smul] at h
  intro y hy
  have := smul_sec_add_smul_sec_subset K K θ s s' hy
  rwa [h] at this

end RieszBases
