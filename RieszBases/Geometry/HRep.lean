module

public import RieszBases.Geometry.BMEquality

@[expose] public section

/-!
# Finite half-space representations of polytopes

For a polytope `P = conv V` with `0 ∈ int P`, the polar body `Q = {y | ⟪y, v⟫ ≤ 1 ∀ v ∈ V}` is compact
and has finitely many extreme points: at an extreme point the tight constraints span the space,
so an extreme point is determined by its set of tight constraints. By Krein–Milman `Q` is the
convex hull of its extreme points, and separation gives
`P = {x | ⟪w, x⟫ ≤ 1 for all extreme points w of Q}` (`eq_setOf_extremePoints_polar`).
Normalizing and symmetrizing gives a finite set `D = -D` of unit vectors with
`P = {x | ⟪u, x⟫ ≤ h_P(u) for all u ∈ D}` (`exists_hrep_unit`).
-/

open MeasureTheory Set Filter Topology Metric
open scoped InnerProductSpace RealInnerProductSpace ENNReal Pointwise

namespace RieszBases

local notation "E^" n => EuclideanSpace ℝ (Fin n)

variable {N : ℕ}

theorem convex_inner_le (y : E^N) (c : ℝ) : Convex ℝ {z : E^N | ⟪y, z⟫ ≤ c} := by
  intro z hz z' hz' a b ha hb hab
  show ⟪y, a • z + b • z'⟫ ≤ c
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  calc a * ⟪y, z⟫ + b * ⟪y, z'⟫ ≤ a * c + b * c :=
        add_le_add (mul_le_mul_of_nonneg_left hz ha) (mul_le_mul_of_nonneg_left hz' hb)
    _ = c := by rw [← add_mul, hab, one_mul]

theorem inner_le_of_mem_convexHull {S : Set (E^N)} {y : E^N} {c : ℝ} (hy : ∀ v ∈ S, ⟪y, v⟫ ≤ c)
    {x : E^N} (hx : x ∈ convexHull ℝ S) : ⟪y, x⟫ ≤ c :=
  convexHull_min (fun v hv => hy v hv) (convex_inner_le y c) hx

/-- The polar body of a finite set. -/
def polarSet (V : Finset (E^N)) : Set (E^N) := {y | ∀ v ∈ V, ⟪y, v⟫ ≤ 1}

theorem isClosed_polarSet (V : Finset (E^N)) : IsClosed (polarSet V) := by
  have : polarSet V = ⋂ v ∈ V, {y : E^N | ⟪y, v⟫ ≤ 1} := by
    ext y; simp [polarSet]
  rw [this]
  exact isClosed_biInter fun v _ => isClosed_le (continuous_id.inner continuous_const)
    continuous_const

theorem convex_polarSet (V : Finset (E^N)) : Convex ℝ (polarSet V) := by
  intro y hy y' hy' a b ha hb hab v hv
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc a * ⟪y, v⟫ + b * ⟪y', v⟫ ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hy v hv) ha) (mul_le_mul_of_nonneg_left (hy' v hv) hb)
    _ = 1 := by rw [mul_one, mul_one, hab]

theorem mem_polarSet_iff {V : Finset (E^N)} {y : E^N} :
    y ∈ polarSet V ↔ ∀ x ∈ convexHull ℝ (V : Set (E^N)), ⟪y, x⟫ ≤ 1 :=
  ⟨fun hy _ hx => inner_le_of_mem_convexHull (fun v hv => hy v hv) hx,
    fun h v hv => h v (subset_convexHull ℝ _ hv)⟩

theorem isBounded_polarSet {V : Finset (E^N)} {r : ℝ} (hr : 0 < r)
    (hball : ball (0 : E^N) r ⊆ convexHull ℝ (V : Set (E^N))) : Bornology.IsBounded (polarSet V) := by
  refine (isBounded_closedBall (x := (0 : E^N)) (r := 2 / r)).subset fun y hy => ?_
  rw [mem_closedBall, dist_zero_right]
  rcases eq_or_ne y 0 with rfl | hy0
  · simp; positivity
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy0
  set x := (r / 2 * ‖y‖⁻¹) • y with hx
  have hxb : x ∈ ball (0 : E^N) r := by
    rw [mem_ball, dist_zero_right, hx, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc,
      inv_mul_cancel₀ hyn.ne', mul_one]
    linarith
  have h1 := (mem_polarSet_iff.1 hy) x (hball hxb)
  rw [hx, real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
  have h2 : r / 2 * ‖y‖ ≤ 1 := by
    calc r / 2 * ‖y‖ = r / 2 * ‖y‖⁻¹ * ‖y‖ ^ 2 := by field_simp
      _ ≤ 1 := h1
  rw [le_div_iff₀ hr]
  linarith

/-- The constraints that are tight at `y`. -/
noncomputable def tight (V : Finset (E^N)) (y : E^N) : Finset (E^N) := V.filter fun v => ⟪y, v⟫ = 1

/-- At an extreme point of the polar body, the tight constraints span the space. -/
theorem span_tight_eq_top {V : Finset (E^N)} {y : E^N}
    (hy : y ∈ (polarSet V).extremePoints ℝ) :
    Submodule.span ℝ (tight V y : Set (E^N)) = ⊤ := by
  by_contra hspan
  set W := Submodule.span ℝ (tight V y : Set (E^N)) with hW
  have hWo : Wᗮ ≠ ⊥ := fun h => hspan (Submodule.orthogonal_eq_bot_iff.1 h)
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWo
  have hwt : ∀ v ∈ tight V y, ⟪w, v⟫ = 0 := fun v hv =>
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span hv) hwW |> fun h => by
      rw [real_inner_comm]; exact h
  have hyQ := hy.1
  -- for small `ε`, both `y + ε w` and `y - ε w` lie in the polar body
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ v ∈ V, ⟪y + ε • w, v⟫ ≤ 1 ∧ ⟪y - ε • w, v⟫ ≤ 1 := by
    rw [eventually_all_finset]
    intro v hv
    by_cases hvt : ⟪y, v⟫ = 1
    · have h0 : ⟪w, v⟫ = 0 := hwt v (Finset.mem_filter.2 ⟨hv, hvt⟩)
      refine Eventually.of_forall fun ε => ?_
      rw [inner_add_left, inner_sub_left, real_inner_smul_left, h0, hvt]
      simp
    · have hlt : ⟪y, v⟫ < 1 := lt_of_le_of_ne (hyQ v hv) hvt
      have hc1 : Continuous fun ε : ℝ => ⟪y + ε • w, v⟫ :=
        (continuous_const.add (continuous_id.smul continuous_const)).inner continuous_const
      have hc2 : Continuous fun ε : ℝ => ⟪y - ε • w, v⟫ :=
        (continuous_const.sub (continuous_id.smul continuous_const)).inner continuous_const
      have e1 : ∀ᶠ ε in 𝓝 (0 : ℝ), ⟪y + ε • w, v⟫ < 1 :=
        hc1.continuousAt.eventually_lt continuousAt_const (by simpa using hlt)
      have e2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ⟪y - ε • w, v⟫ < 1 :=
        hc2.continuousAt.eventually_lt continuousAt_const (by simpa using hlt)
      filter_upwards [e1, e2] with ε h1 h2
      exact ⟨h1.le, h2.le⟩
  obtain ⟨ε, hε, hεpos⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).exists
  have hp : y + ε • w ∈ polarSet V := fun v hv => (hε v hv).1
  have hm : y - ε • w ∈ polarSet V := fun v hv => (hε v hv).2
  have hseg : y ∈ openSegment ℝ (y - ε • w) (y + ε • w) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have heq := hy.2 hm hp hseg
  have : ε • w = 0 := by
    have h2 : y - ε • w - y = 0 := by rw [heq, sub_self]
    rw [sub_sub_cancel_left, neg_eq_zero] at h2
    exact h2
  rcases smul_eq_zero.1 this with h | h
  · exact (ne_of_gt hεpos) h
  · exact hw0 h

/-- An extreme point of the polar body is determined by its tight constraints. -/
theorem eq_of_tight_eq {V : Finset (E^N)} {y y' : E^N} (hy : y ∈ (polarSet V).extremePoints ℝ)
    (h : tight V y = tight V y') : y = y' := by
  have hmem : y - y' ∈ (Submodule.span ℝ (tight V y : Set (E^N)))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    refine Submodule.span_induction (p := fun v _ => ⟪v, y - y'⟫ = 0) (fun v hv => ?_)
      (by simp) (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha => by rw [real_inner_smul_left, ha, mul_zero]) hv
    have h1 : ⟪y, v⟫ = 1 := (Finset.mem_filter.1 hv).2
    have hv' : v ∈ tight V y' := h ▸ hv
    have h2 : ⟪y', v⟫ = 1 := (Finset.mem_filter.1 hv').2
    rw [inner_sub_right, real_inner_comm y v, real_inner_comm y' v, h1, h2, sub_self]
  rw [span_tight_eq_top hy, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem
  exact hmem

theorem finite_extremePoints_polarSet (V : Finset (E^N)) :
    ((polarSet V).extremePoints ℝ).Finite := by
  refine Set.Finite.of_finite_image (f := tight V) ?_ fun y hy y' _ h => eq_of_tight_eq hy h
  refine (V.powerset.finite_toSet).subset ?_
  rintro _ ⟨y, -, rfl⟩
  exact Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _))

/-- **Half-space representation**: `P = {x | ⟪w, x⟫ ≤ 1 for all extreme points w of the polar}`. -/
theorem eq_setOf_extremePoints_polar {V : Finset (E^N)} {r : ℝ} (hr : 0 < r)
    (hball : ball (0 : E^N) r ⊆ convexHull ℝ (V : Set (E^N))) :
    convexHull ℝ (V : Set (E^N)) =
      {x | ∀ w ∈ (polarSet V).extremePoints ℝ, ⟪w, x⟫ ≤ 1} := by
  set P := convexHull ℝ (V : Set (E^N)) with hPdef
  set Q := polarSet V with hQ
  have hQc : IsCompact Q :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_polarSet V) (isBounded_polarSet hr hball)
  have hfin := finite_extremePoints_polarSet V
  have hKM : Q = convexHull ℝ (Q.extremePoints ℝ) := by
    have h := closure_convexHull_extremePoints hQc (convex_polarSet V)
    rw [(hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq] at h
    exact h.symm
  refine Subset.antisymm (fun x hx w hw => (mem_polarSet_iff.1 hw.1) x hx) fun x hx => ?_
  by_contra hxP
  have hPc : IsClosed P := (V.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  obtain ⟨f, u, hfP, hfx⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hPc hxP
  have hu : 0 < u := by
    have := hfP 0 (hball (mem_ball_self hr))
    rwa [map_zero] at this
  set y := u⁻¹ • (InnerProductSpace.toDual ℝ (E^N)).symm f with hy
  have hfy : ∀ z, ⟪y, z⟫ = u⁻¹ * f z := fun z => by
    rw [hy, real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
  have hyQ : y ∈ Q := by
    refine mem_polarSet_iff.2 fun z hz => ?_
    rw [hfy, inv_mul_le_iff₀ hu, mul_one]
    exact (hfP z hz).le
  have hyx : 1 < ⟪y, x⟫ := by
    rw [hfy, lt_inv_mul_iff₀ hu, mul_one]
    exact hfx
  rw [hKM] at hyQ
  have : ⟪y, x⟫ ≤ 1 := by
    have h := inner_le_of_mem_convexHull (S := Q.extremePoints ℝ) (y := x) (c := 1)
      (fun w hw => by rw [real_inner_comm]; exact hx w hw) hyQ
    rwa [real_inner_comm] at h
  linarith

/-- **Normalized half-space representation**: a finite symmetric set `D` of unit vectors with
`P = {x | ⟪u, x⟫ ≤ h_P(u) ∀ u ∈ D}`. -/
theorem exists_hrep_unit {V : Finset (E^N)} {r : ℝ} (hr : 0 < r)
    (hball : ball (0 : E^N) r ⊆ convexHull ℝ (V : Set (E^N))) :
    ∃ D : Finset (E^N), (∀ u ∈ D, ‖u‖ = 1) ∧ (∀ u ∈ D, -u ∈ D) ∧
      convexHull ℝ (V : Set (E^N)) =
        {x | ∀ u ∈ D, ⟪u, x⟫ ≤ suppFun (convexHull ℝ (V : Set (E^N))) u} := by
  classical
  set P := convexHull ℝ (V : Set (E^N)) with hPdef
  have hPc : IsCompact P := V.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  set W := (finite_extremePoints_polarSet V).toFinset.filter (· ≠ 0) with hW
  set nrm : (E^N) → E^N := fun w => ‖w‖⁻¹ • w with hnrm
  set D := W.image nrm ∪ W.image (fun w => -nrm w) with hD
  have hWmem : ∀ w ∈ W, w ∈ (polarSet V).extremePoints ℝ ∧ w ≠ 0 := fun w hw => by
    rw [hW, Finset.mem_filter, Set.Finite.mem_toFinset] at hw; exact hw
  have hnorm : ∀ w : E^N, w ≠ 0 → ‖nrm w‖ = 1 := fun w hw => by
    rw [hnrm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
  refine ⟨D, fun u hu => ?_, fun u hu => ?_, ?_⟩
  · rcases Finset.mem_union.1 hu with h | h
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h; exact hnorm w (hWmem w hw).2
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h; rw [norm_neg]; exact hnorm w (hWmem w hw).2
  · rcases Finset.mem_union.1 hu with h | h
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨w, hw, rfl⟩)
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h
      rw [neg_neg]
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨w, hw, rfl⟩)
  refine Subset.antisymm (fun x hx u _ => le_suppFun hPc u hx) fun x hx => ?_
  rw [hPdef, eq_setOf_extremePoints_polar hr hball]
  intro w hw
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  have hwW : w ∈ W := by
    rw [hW, Finset.mem_filter, Set.Finite.mem_toFinset]; exact ⟨hw, hw0⟩
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have h1 := hx (nrm w) (Finset.mem_union_left _ (Finset.mem_image.2 ⟨w, hwW, rfl⟩))
  have h2 : suppFun P (nrm w) ≤ ‖w‖⁻¹ := by
    refine suppFun_le ⟨0, hball (mem_ball_self hr)⟩ _ fun p hp => ?_
    rw [hnrm, real_inner_smul_left]
    calc ‖w‖⁻¹ * ⟪w, p⟫ ≤ ‖w‖⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left ((mem_polarSet_iff.1 hw.1) p hp) (inv_nonneg.2 hwn.le)
      _ = ‖w‖⁻¹ := mul_one _
  have h3 : ⟪w, x⟫ = ‖w‖ * ⟪nrm w, x⟫ := by
    rw [hnrm, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hwn.ne', one_mul]
  rw [h3]
  calc ‖w‖ * ⟪nrm w, x⟫ ≤ ‖w‖ * ‖w‖⁻¹ := mul_le_mul_of_nonneg_left (h1.trans h2) hwn.le
    _ = 1 := mul_inv_cancel₀ hwn.ne'

end RieszBases
