module

public import RieszBases.Geometry.MinkowskiSlab
public import RieszBases.Defs

@[expose] public section

/-!
# Minkowski uniqueness for opposite faces

`isCentrallySymmetric_of_faceArea_even`: a polytope `P ⊆ ℝ^{n+1}`, `n ≥ 1`, with nonempty interior
such that `A(P, u) = A(P, -u)` for every unit vector `u` is centrally symmetric.

Proof: with `0 ∈ int P`, a finite symmetric half-space representation `P = ⋂_{u ∈ D} {⟪u,·⟫ ≤ h(u)}`
and `δ(u) = h(-u) - h(u)`, the bodies `M_θ = (1-θ) P + θ (-P)` lie in
`Q_θ = ⋂ {⟪u,·⟫ ≤ h(u) + θ δ(u)}`, and the slab estimates give
`|Q_θ| ≤ |P| + θ ∑ δ(u) A(P,u) + o(θ) = |P| + o(θ)` (`first_variation`). By Brunn–Minkowski
this forces `|M_{1/2}| = |P|`, and the equality case gives `-P = P + w`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped InnerProductSpace RealInnerProductSpace ENNReal Pointwise

namespace RieszBases

local notation "E^" n => EuclideanSpace ℝ (Fin n)

/-! ### A Bonferroni inequality -/

theorem measureReal_biUnion_ge {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [DecidableEq ι]
    (s : Finset ι) (A : ι → Set α) (hA : ∀ i ∈ s, MeasurableSet (A i))
    (hfin : ∀ i ∈ s, μ (A i) ≠ ∞) :
    ∑ i ∈ s, (μ.real (A i) - ∑ j ∈ s.erase i, μ.real (A i ∩ A j)) ≤ μ.real (⋃ i ∈ s, A i) := by
  set A' : ι → Set α := fun i => A i \ ⋃ j ∈ s.erase i, A j with hA'
  have hdisj : (s : Set ι).PairwiseDisjoint A' := by
    intro i hi j hj hij
    refine Set.disjoint_left.2 fun x hxi hxj => ?_
    exact hxj.2 (mem_biUnion (Finset.mem_erase.2 ⟨hij, hi⟩) hxi.1)
  have hmeas' : ∀ i ∈ s, MeasurableSet (A' i) := fun i hi =>
    (hA i hi).diff (Finset.measurableSet_biUnion _ fun j hj => hA j (Finset.mem_of_mem_erase hj))
  have hfin' : ∀ i ∈ s, μ (A' i) ≠ ∞ := fun i hi =>
    ne_top_of_le_ne_top (hfin i hi) (measure_mono sdiff_subset)
  have hU : μ (⋃ i ∈ s, A i) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 hfin) (measure_biUnion_finset_le _ _)
  calc ∑ i ∈ s, (μ.real (A i) - ∑ j ∈ s.erase i, μ.real (A i ∩ A j))
      ≤ ∑ i ∈ s, μ.real (A' i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 : μ.real (A i ∩ ⋃ j ∈ s.erase i, A j) + μ.real (A' i) = μ.real (A i) :=
          measureReal_inter_add_sdiff (Finset.measurableSet_biUnion _ fun j hj =>
            hA j (Finset.mem_of_mem_erase hj)) (hfin i hi)
        have h2 : μ.real (A i ∩ ⋃ j ∈ s.erase i, A j) ≤ ∑ j ∈ s.erase i, μ.real (A i ∩ A j) := by
          rw [inter_iUnion₂]
          exact measureReal_biUnion_finset_le _ _
        linarith
    _ = μ.real (⋃ i ∈ s, A' i) := (measureReal_biUnion_finset hdisj hmeas' hfin').symm
    _ ≤ μ.real (⋃ i ∈ s, A i) :=
        measureReal_mono (iUnion₂_mono fun i _ => sdiff_subset) hU

/-! ### Translations -/

variable {n : ℕ}

theorem volume_image_add_right {m : ℕ} (S : Set (E^m)) (a : E^m) :
    volume ((fun y => y + a) '' S) = volume S := by
  rw [image_add_right, measure_preimage_add_right]

theorem faceArea_translate (C : Set (E^(n + 1))) (p u : E^(n + 1)) :
    faceArea ((fun x => x - p) '' C) u = faceArea C u := by
  have hface : face ((fun x => x - p) '' C) u = (fun x => x - p) '' face C u := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hmax⟩
      refine ⟨x, ⟨hx, fun z hz => ?_⟩, rfl⟩
      have := hmax (z - p) ⟨z, hz, rfl⟩
      rw [inner_sub_right, inner_sub_right] at this
      linarith
    · rintro ⟨x, ⟨hx, hmax⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      rw [inner_sub_right, inner_sub_right]
      linarith [hmax z hz]
  have himg : tailE '' (rotTo u '' face ((fun x => x - p) '' C) u) =
      (fun y => y + -tailE (rotTo u p)) '' (tailE '' (rotTo u '' face C u)) := by
    rw [hface]
    simp only [image_image]
    refine image_congr fun x _ => ?_
    rw [map_sub, sub_eq_add_neg, tailE_add, tailE_neg]
  rw [faceArea, faceArea, himg, volume_image_add_right]

/-! ### The first variation -/

theorem isClosed_setOf_forall_inner_le {N : ℕ} (D : Finset (E^N)) (c : (E^N) → ℝ) :
    IsClosed {x : E^N | ∀ v ∈ D, ⟪v, x⟫ ≤ c v} := by
  have : {x : E^N | ∀ v ∈ D, ⟪v, x⟫ ≤ c v} = ⋂ v ∈ D, {x | ⟪v, x⟫ ≤ c v} := by
    ext x; simp
  rw [this]
  exact isClosed_biInter fun v _ => isClosed_le (continuous_const.inner continuous_id)
    continuous_const

theorem eventually_nhdsGT_of_forall {p : ℝ → Prop} {θ₁ : ℝ} (hθ₁ : 0 < θ₁)
    (h : ∀ θ, 0 < θ → θ ≤ θ₁ → p θ) : ∀ᶠ θ in 𝓝[>] (0 : ℝ), p θ := by
  filter_upwards [Ioc_mem_nhdsGT hθ₁] with θ hθ using h θ hθ.1 hθ.2

/-- **First variation bound**: `|(1-θ)P + θ(-P)| ≤ |P| + εθ` for small `θ > 0`, when opposite faces
have equal areas and `0 ∈ int P`. -/
theorem first_variation {V : Finset (E^(n + 1))} {r : ℝ} (hr : 0 < r)
    (hball : ball (0 : E^(n + 1)) r ⊆ convexHull ℝ (V : Set (E^(n + 1))))
    (heven : ∀ u : E^(n + 1), ‖u‖ = 1 →
      faceArea (convexHull ℝ (V : Set (E^(n + 1)))) u =
        faceArea (convexHull ℝ (V : Set (E^(n + 1)))) (-u))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      volume.real ((1 - θ) • convexHull ℝ (V : Set (E^(n + 1))) +
        θ • ((-1 : ℝ) • convexHull ℝ (V : Set (E^(n + 1))))) ≤
        volume.real (convexHull ℝ (V : Set (E^(n + 1)))) + ε * θ := by
  classical
  set P := convexHull ℝ (V : Set (E^(n + 1))) with hPdef
  have hPc : IsCompact P := V.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hPcv : Convex ℝ P := convex_convexHull ℝ _
  have h0P : (0 : E^(n + 1)) ∈ P := hball (mem_ball_self hr)
  have hPm : MeasurableSet P := hPc.isClosed.measurableSet
  obtain ⟨D, hDu, hDneg, hrep⟩ := exists_hrep_unit hr hball
  set h : (E^(n + 1)) → ℝ := fun u => suppFun P u with hh
  have hpos : ∀ u : E^(n + 1), ‖u‖ = 1 → 0 < h u := by
    intro u hu
    have hm : (r / 2) • u ∈ P := hball (by
      rw [mem_ball, dist_zero_right, norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)]
      linarith)
    have := le_suppFun hPc u hm
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at this
    show 0 < suppFun P u
    linarith
  set δ : (E^(n + 1)) → ℝ := fun u => h (-u) - h u with hδ
  have hδneg : ∀ u, δ (-u) = -δ u := fun u => by simp only [hδ, neg_neg]; ring
  set A : (E^(n + 1)) → ℝ := fun u => (faceArea P u).toReal with hA
  have hA0 : ∀ u, 0 ≤ A u := fun u => ENNReal.toReal_nonneg
  -- the cancellation `∑ δ A = 0`
  have hcancel : ∑ u ∈ D, δ u * A u = 0 := by
    have himage : D.image (fun u => -u) = D := by
      refine Finset.Subset.antisymm (fun x hx => ?_) fun x hx => ?_
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx; exact hDneg u hu
      · exact Finset.mem_image.2 ⟨-x, hDneg x hx, neg_neg x⟩
    have h1 : ∑ u ∈ D, δ u * A u = ∑ u ∈ D, δ (-u) * A (-u) := by
      conv_lhs => rw [← himage]
      rw [Finset.sum_image fun x _ y _ hxy => neg_injective hxy]
    have h2 : ∑ u ∈ D, δ (-u) * A (-u) = -∑ u ∈ D, δ u * A u := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [hδneg]
      have : A (-u) = A u := by simp only [hA]; rw [← heven u (hDu u hu)]
      rw [this]; ring
    linarith
  obtain ⟨R, hR⟩ : ∃ R, P ⊆ closedBall (0 : E^(n + 1)) R :=
    hPc.isBounded.subset_closedBall 0
  -- the sets
  set Qθ : ℝ → Set (E^(n + 1)) := fun θ =>
    closedBall 0 R ∩ {x | ∀ v ∈ D, ⟪v, x⟫ ≤ h v + θ * δ v} with hQθ
  set Qp : ℝ → Set (E^(n + 1)) := fun θ =>
    closedBall 0 R ∩ {x | ∀ v ∈ D, ⟪v, x⟫ ≤ h v + θ * max (δ v) 0} with hQp
  set slab : (E^(n + 1)) → ℝ → Set (E^(n + 1)) := fun u θ =>
    Qp θ ∩ {x | h u < ⟪u, x⟫ ∧ ⟪u, x⟫ ≤ h u + θ * δ u} with hslab
  set Sg : (E^(n + 1)) → ℝ → Set (E^(n + 1)) := fun u θ => P ∩ {x | h u + θ * δ u < ⟪u, x⟫}
    with hSg
  set Dp := D.filter fun u => 0 < δ u with hDp
  set Dm := D.filter fun u => δ u < 0 with hDm
  have hQθc : ∀ θ, IsCompact (Qθ θ) := fun θ =>
    (isCompact_closedBall 0 R).inter_right (isClosed_setOf_forall_inner_le D _)
  have hQpc : ∀ θ, IsCompact (Qp θ) := fun θ =>
    (isCompact_closedBall 0 R).inter_right (isClosed_setOf_forall_inner_le D _)
  have hcont_u : ∀ u : E^(n + 1), Continuous fun x : E^(n + 1) => ⟪u, x⟫ :=
    fun u => continuous_const.inner continuous_id
  have hslabm : ∀ u θ, MeasurableSet (slab u θ) := fun u θ =>
    (hQpc θ).isClosed.measurableSet.inter
      ((isOpen_lt continuous_const (hcont_u u)).measurableSet.inter
        (isClosed_le (hcont_u u) continuous_const).measurableSet)
  have hSgm : ∀ u θ, MeasurableSet (Sg u θ) := fun u θ =>
    hPm.inter (isOpen_lt continuous_const (hcont_u u)).measurableSet
  have hSgfin : ∀ u θ, volume (Sg u θ) ≠ ∞ := fun u θ =>
    ne_top_of_le_ne_top hPc.measure_lt_top.ne (measure_mono inter_subset_left)
  have hslabfin : ∀ u θ, volume (slab u θ) ≠ ∞ := fun u θ =>
    ne_top_of_le_ne_top (hQpc θ).measure_lt_top.ne (measure_mono inter_subset_left)
  -- F1: `M_θ ⊆ Q_θ`
  have hF1 : ∀ θ, 0 ≤ θ → θ ≤ 1 → (1 - θ) • P + θ • ((-1 : ℝ) • P) ⊆ Qθ θ := by
    rintro θ hθ0 hθ1 _ ⟨_, ⟨p, hp, rfl⟩, _, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
    refine ⟨?_, fun v hv => ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      have hp' := hR hp; have hq' := hR hq
      rw [mem_closedBall, dist_zero_right] at hp' hq'
      calc ‖(1 - θ) • p + θ • (-1 : ℝ) • q‖ ≤ ‖(1 - θ) • p‖ + ‖θ • (-1 : ℝ) • q‖ := norm_add_le _ _
        _ = (1 - θ) * ‖p‖ + θ * ‖q‖ := by
            rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
              Real.norm_of_nonneg hθ0, norm_neg, norm_one, one_mul]
        _ ≤ (1 - θ) * R + θ * R := add_le_add (mul_le_mul_of_nonneg_left hp' (by linarith))
            (mul_le_mul_of_nonneg_left hq' hθ0)
        _ = R := by ring
    · have h1 := le_suppFun hPc v hp
      have h2 := le_suppFun hPc (-v) hq
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        neg_one_mul]
      rw [inner_neg_left] at h2
      simp only [hδ, hh]
      nlinarith
  -- F3: `Q_θ \ P ⊆ ⋃_{Dp} slab`
  have hF3 : ∀ θ, 0 < θ → Qθ θ \ P ⊆ ⋃ u ∈ Dp, slab u θ := by
    rintro θ hθ x ⟨⟨hxB, hxQ⟩, hxP⟩
    have : ∃ u ∈ D, h u < ⟪u, x⟫ := by
      by_contra hcon
      push Not at hcon
      apply hxP
      rw [hPdef, hrep]
      exact fun u hu => hcon u hu
    obtain ⟨u, hu, hux⟩ := this
    have hle := hxQ u hu
    have hδu : 0 < δ u := by
      by_contra hneg; push Not at hneg
      have : θ * δ u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ.le hneg
      linarith
    refine mem_biUnion (Finset.mem_filter.2 ⟨hu, hδu⟩) ⟨⟨hxB, fun v hv => ?_⟩, hux, hle⟩
    exact (hxQ v hv).trans (by
      have := le_max_left (δ v) 0
      nlinarith)
  -- F4: `⋃_{Dm} Sg ⊆ P \ Q_θ`
  have hF4 : ∀ θ, ⋃ u ∈ Dm, Sg u θ ⊆ P \ Qθ θ := by
    intro θ x hx
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 hx
    refine ⟨hxu.1, fun hxQ => ?_⟩
    have := hxQ.2 u (Finset.mem_filter.1 hu).1
    exact absurd hxu.2 (not_lt.2 this)
  -- the deterministic inequality
  have hmain : ∀ θ, 0 < θ → θ ≤ 1 →
      volume.real ((1 - θ) • P + θ • ((-1 : ℝ) • P)) ≤
        volume.real P + ∑ u ∈ D,
          ((if 0 < δ u then volume.real (slab u θ) else 0) -
            (if δ u < 0 then (volume.real (Sg u θ) -
              ∑ v ∈ Dm.erase u, volume.real (Sg u θ ∩ Sg v θ)) else 0)) := by
    intro θ hθ hθ1
    have hQfin : volume (Qθ θ) ≠ ∞ := (hQθc θ).measure_lt_top.ne
    have hQm : MeasurableSet (Qθ θ) := (hQθc θ).isClosed.measurableSet
    have e1 := measureReal_inter_add_sdiff (μ := volume) (s := Qθ θ) hPm hQfin
    have e2 := measureReal_inter_add_sdiff (μ := volume) (s := P) hQm hPc.measure_lt_top.ne
    have h3 : volume.real (Qθ θ \ P) ≤ ∑ u ∈ Dp, volume.real (slab u θ) :=
      (measureReal_mono (hF3 θ hθ) (ne_top_of_le_ne_top
        (ENNReal.sum_ne_top.2 fun u _ => hslabfin u θ) (measure_biUnion_finset_le _ _))).trans
        (measureReal_biUnion_finset_le _ _)
    have h4 := measureReal_biUnion_ge Dm (fun u => Sg u θ) (fun u _ => hSgm u θ)
      (fun u _ => hSgfin u θ)
    have h5 : volume.real (⋃ u ∈ Dm, Sg u θ) ≤ volume.real (P \ Qθ θ) :=
      measureReal_mono (hF4 θ) (ne_top_of_le_ne_top hPc.measure_lt_top.ne
        (measure_mono sdiff_subset))
    have h6 : volume.real ((1 - θ) • P + θ • ((-1 : ℝ) • P)) ≤ volume.real (Qθ θ) :=
      measureReal_mono (hF1 θ hθ.le hθ1) hQfin
    have hsplit : ∑ u ∈ D, ((if 0 < δ u then volume.real (slab u θ) else 0) -
        (if δ u < 0 then (volume.real (Sg u θ) -
          ∑ v ∈ Dm.erase u, volume.real (Sg u θ ∩ Sg v θ)) else 0)) =
        ∑ u ∈ Dp, volume.real (slab u θ) -
          ∑ u ∈ Dm, (volume.real (Sg u θ) - ∑ v ∈ Dm.erase u, volume.real (Sg u θ ∩ Sg v θ)) := by
      rw [Finset.sum_sub_distrib, hDp, hDm, Finset.sum_filter, Finset.sum_filter]
    have e1' : volume.real (P ∩ Qθ θ) + volume.real (Qθ θ \ P) = volume.real (Qθ θ) := by
      rw [inter_comm]; exact e1
    rw [hsplit]
    linarith
  -- eventual estimates
  set C : ℝ := ((D.card : ℝ) + 1) * ∑ u ∈ D, |δ u| with hC
  have hC0 : 0 ≤ C :=
    mul_nonneg (Nat.cast_add_one_pos D.card).le (Finset.sum_nonneg fun u _ => abs_nonneg _)
  set ε₁ := ε / (C + 1) with hε₁def
  have hε₁ : 0 < ε₁ := div_pos hε (by linarith)
  have hper : ∀ u ∈ D, ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      ((if 0 < δ u then volume.real (slab u θ) else 0) -
        (if δ u < 0 then (volume.real (Sg u θ) -
          ∑ v ∈ Dm.erase u, volume.real (Sg u θ ∩ Sg v θ)) else 0)) ≤
        θ * (δ u * A u) + θ * (|δ u| * ε₁ * ((D.card : ℝ) + 1)) := by
    intro u hu
    have hu1 := hDu u hu
    rcases lt_trichotomy (δ u) 0 with hneg | hzero | hposδ
    · -- lower part
      have hnot : ¬ 0 < δ u := not_lt.2 hneg.le
      -- pyramid bound for `Sg u θ`
      have hcpow : Tendsto (fun θ : ℝ => (1 - θ * (-δ u) / h u) ^ n) (𝓝[>] 0) (𝓝 1) := by
        have : Continuous fun θ : ℝ => (1 - θ * (-δ u) / h u) ^ n := by fun_prop
        have h1 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using h1
      have hev1 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 1 - ε₁ / (A u + 1) < (1 - θ * (-δ u) / h u) ^ n :=
        hcpow.eventually (Ioi_mem_nhds (by
          have : 0 < ε₁ / (A u + 1) := div_pos hε₁ (by linarith [hA0 u])
          linarith))
      have hev2 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ * (-δ u) ≤ h u := by
        refine eventually_nhdsGT_of_forall (θ₁ := h u / (-δ u))
          (div_pos (hpos u hu1) (by linarith)) fun θ _ hθ => ?_
        rwa [le_div_iff₀ (by linarith)] at hθ
      have hlow : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ * (-δ u) * (A u - ε₁) ≤ volume.real (Sg u θ) := by
        filter_upwards [hev1, hev2, self_mem_nhdsWithin] with θ h1 h2 hθ
        have hθ' : (0 : ℝ) < θ := hθ
        have hpyr := pyramid_lower hu1 hPc hPcv h0P (hpos u hu1)
          (mul_nonneg hθ'.le (by linarith : (0 : ℝ) ≤ -δ u)) h2
        have hset : P ∩ {x | suppFun P u - θ * -δ u < ⟪u, x⟫} = Sg u θ := by
          simp only [hSg, hh, mul_neg, sub_neg_eq_add]
        rw [hset] at hpyr
        refine le_trans ?_ hpyr
        have hAu := hA0 u
        have hfac : A u - ε₁ ≤ (1 - θ * -δ u / suppFun P u) ^ n * (faceArea P u).toReal := by
          have h3 : (1 - ε₁ / (A u + 1)) * A u ≤ (1 - θ * -δ u / suppFun P u) ^ n * A u :=
            mul_le_mul_of_nonneg_right h1.le hAu
          have h4 : A u - ε₁ ≤ (1 - ε₁ / (A u + 1)) * A u := by
            rw [sub_mul, one_mul, div_mul_eq_mul_div]
            have : ε₁ * A u / (A u + 1) ≤ ε₁ := by
              rw [div_le_iff₀ (by linarith)]; nlinarith
            linarith
          exact h4.trans h3
        calc θ * -δ u * (A u - ε₁) ≤ θ * -δ u * ((1 - θ * -δ u / suppFun P u) ^ n *
              (faceArea P u).toReal) :=
              mul_le_mul_of_nonneg_left hfac (mul_nonneg hθ'.le (by linarith))
          _ = θ * -δ u * (1 - θ * -δ u / suppFun P u) ^ n * (faceArea P u).toReal := by ring
      -- overlaps
      have hover : ∀ v ∈ Dm.erase u, ∀ᶠ θ in 𝓝[>] (0 : ℝ),
          volume.real (Sg u θ ∩ Sg v θ) ≤ θ * (-δ u) * ε₁ := by
        intro v hv
        have hvD := Finset.mem_of_mem_erase hv
        have hvu : v ≠ u := Finset.ne_of_mem_erase hv
        have hvδ : δ v < 0 := (Finset.mem_filter.1 hvD).2
        have hvD' : v ∈ D := (Finset.mem_filter.1 hvD).1
        have hvu' : v ≠ -u := by
          intro heq
          rw [heq, hδneg] at hvδ
          linarith
        set C' : ℝ → Set (E^(n + 1)) := fun θ =>
          P ∩ {x | h u + θ * δ u ≤ ⟪u, x⟫} ∩ {x | h v + θ * δ v ≤ ⟪v, x⟫} with hC'
        obtain ⟨θ₁, hθ₁, hlim⟩ := limit_tail u (C := C') (C₀ := face P u ∩ face P v)
          (fun θ _ => (hPc.inter_right (isClosed_le continuous_const (hcont_u u))).inter_right
            (isClosed_le continuous_const (hcont_u v)))
          (fun θ θ' _ hθθ' x hx => ⟨⟨hx.1.1, by
            have := hx.1.2; simp only [mem_ofPred_eq] at this ⊢; nlinarith⟩, by
            have := hx.2; simp only [mem_ofPred_eq] at this ⊢; nlinarith⟩)
          (fun x => by
            constructor
            · intro hx
              have hxP : x ∈ P := (hx 1 one_pos).1.1
              refine ⟨(face_eq_inter hPc u).symm ▸ ⟨hxP, ?_⟩,
                (face_eq_inter hPc v).symm ▸ ⟨hxP, ?_⟩⟩
              · show suppFun P u ≤ ⟪u, x⟫
                by_contra hcon; push Not at hcon
                have := (hx ((h u - ⟪u, x⟫) / (2 * (-δ u))) (div_pos (by
                  simp only [hh] at hcon ⊢; linarith) (by linarith))).1.2
                simp only [mem_ofPred_eq] at this
                have hne : δ u ≠ 0 := hneg.ne
                have e : (h u - ⟪u, x⟫) / (2 * -δ u) * δ u = -((h u - ⟪u, x⟫) / 2) := by
                  field_simp
                rw [e] at this
                simp only [hh] at this hcon
                linarith
              · show suppFun P v ≤ ⟪v, x⟫
                by_contra hcon; push Not at hcon
                have := (hx ((h v - ⟪v, x⟫) / (2 * (-δ v))) (div_pos (by
                  simp only [hh] at hcon ⊢; linarith) (by linarith))).2
                simp only [mem_ofPred_eq] at this
                have hne : δ v ≠ 0 := hvδ.ne
                have e : (h v - ⟪v, x⟫) / (2 * -δ v) * δ v = -((h v - ⟪v, x⟫) / 2) := by
                  field_simp
                rw [e] at this
                simp only [hh] at this hcon
                linarith
            · rintro ⟨hxu, hxv⟩ θ hθ
              have hxu' := (face_eq_inter hPc u) ▸ hxu
              have hxv' := (face_eq_inter hPc v) ▸ hxv
              refine ⟨⟨hxu'.1, ?_⟩, ?_⟩
              · have := hxu'.2; simp only [mem_ofPred_eq, hh] at this ⊢; nlinarith
              · have := hxv'.2; simp only [mem_ofPred_eq, hh] at this ⊢; nlinarith)
          hε₁
        have hzero : volume.real (tailE '' (rotTo u '' (face P u ∩ face P v))) = 0 := by
          rw [measureReal_def, volume_tail_face_inter hu1 (hDu v hvD') hvu hvu' hPc,
            ENNReal.toReal_zero]
        refine eventually_nhdsGT_of_forall hθ₁ fun θ hθ hθθ₁ => ?_
        have hsl := slab_upper hu1 ((hSgm u θ).inter (hSgm v θ))
          ((hPc.inter_right (isClosed_le continuous_const (hcont_u u))).inter_right
            (isClosed_le continuous_const (hcont_u v)))
          (a := h u + θ * δ u) (b := h u) (by nlinarith)
          (fun x hx => ⟨hx.1.2, le_suppFun hPc u hx.1.1,
            ⟨⟨hx.1.1, by exact le_of_lt (show h u + θ * δ u < ⟪u, x⟫ from hx.1.2)⟩,
              by exact le_of_lt (show h v + θ * δ v < ⟪v, x⟫ from hx.2.2)⟩⟩)
        have hl := hlim θ hθ hθθ₁
        rw [hzero, zero_add] at hl
        calc volume.real (Sg u θ ∩ Sg v θ)
            ≤ (h u - (h u + θ * δ u)) * volume.real (tailE '' (rotTo u '' C' θ)) := hsl
          _ ≤ (h u - (h u + θ * δ u)) * ε₁ :=
              mul_le_mul_of_nonneg_left hl (by nlinarith)
          _ = θ * (-δ u) * ε₁ := by ring
      have hoverall : ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ v ∈ Dm.erase u,
          volume.real (Sg u θ ∩ Sg v θ) ≤ θ * (-δ u) * ε₁ :=
        (eventually_all_finset _).2 hover
      filter_upwards [hlow, hoverall, self_mem_nhdsWithin] with θ h1 h2 hθ
      rw [ite_eq_right hnot, ite_eq_left hneg]
      have hθ' : (0 : ℝ) < θ := hθ
      have hsum : ∑ v ∈ Dm.erase u, volume.real (Sg u θ ∩ Sg v θ) ≤
          (D.card : ℝ) * (θ * (-δ u) * ε₁) := by
        calc ∑ v ∈ Dm.erase u, volume.real (Sg u θ ∩ Sg v θ)
            ≤ ∑ v ∈ Dm.erase u, θ * (-δ u) * ε₁ := Finset.sum_le_sum h2
          _ = ((Dm.erase u).card : ℝ) * (θ * (-δ u) * ε₁) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (D.card : ℝ) * (θ * (-δ u) * ε₁) := by
              refine mul_le_mul_of_nonneg_right ?_
                (mul_nonneg (mul_nonneg hθ'.le (by linarith)) hε₁.le)
              exact_mod_cast (Finset.card_erase_le).trans (Finset.card_filter_le _ _)
      rw [abs_of_neg hneg]
      have key : (0 : ℝ) - (volume.real (Sg u θ) - ∑ v ∈ Dm.erase u,
          volume.real (Sg u θ ∩ Sg v θ)) ≤
          (D.card : ℝ) * (θ * (-δ u) * ε₁) - θ * (-δ u) * (A u - ε₁) := by linarith
      calc (0 : ℝ) - (volume.real (Sg u θ) - ∑ v ∈ Dm.erase u, volume.real (Sg u θ ∩ Sg v θ))
          ≤ (D.card : ℝ) * (θ * (-δ u) * ε₁) - θ * (-δ u) * (A u - ε₁) := key
        _ = θ * (δ u * A u) + θ * (-δ u * ε₁ * ((D.card : ℝ) + 1)) := by ring
    · have h1 : ¬ 0 < δ u := by rw [hzero]; exact lt_irrefl 0
      have h2 : ¬ δ u < 0 := by rw [hzero]; exact lt_irrefl 0
      refine Eventually.of_forall fun θ => ?_
      rw [ite_eq_right h1, ite_eq_right h2, hzero, abs_zero]
      exact le_of_eq (by ring)
    · -- upper part
      have hnot : ¬ δ u < 0 := not_lt.2 hposδ.le
      set C' : ℝ → Set (E^(n + 1)) := fun θ => Qp θ ∩ {x | h u ≤ ⟪u, x⟫} with hC'
      obtain ⟨θ₁, hθ₁, hlim⟩ := limit_tail u (C := C') (C₀ := face P u)
        (fun θ _ => (hQpc θ).inter_right (isClosed_le continuous_const (hcont_u u)))
        (fun θ θ' hθ hθθ' x hx => ⟨⟨hx.1.1, fun v hv => (hx.1.2 v hv).trans (by
          have := le_max_right (δ v) 0; nlinarith)⟩, hx.2⟩)
        (fun x => by
          constructor
          · intro hx
            have hxP : x ∈ P := by
              rw [hPdef, hrep]
              intro v hv
              by_contra hcon; push Not at hcon
              have hm := le_max_right (δ v) 0
              have := (hx ((⟪v, x⟫ - h v) / (2 * (max (δ v) 0 + 1))) (div_pos (by
                simp only [hh]; linarith) (by linarith))).1.2 v hv
              have e : (⟪v, x⟫ - h v) / (2 * (max (δ v) 0 + 1)) * max (δ v) 0 ≤
                  (⟪v, x⟫ - h v) / 2 := by
                rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
                have : 0 < ⟪v, x⟫ - h v := by simp only [hh]; linarith
                nlinarith
              simp only [hh] at this e hcon
              linarith
            exact (face_eq_inter hPc u).symm ▸ ⟨hxP, (hx 1 one_pos).2⟩
          · intro hx θ hθ
            have hx' := (face_eq_inter hPc u) ▸ hx
            refine ⟨⟨hR hx'.1, fun v hv => (le_suppFun hPc v hx'.1).trans ?_⟩, hx'.2⟩
            have := le_max_right (δ v) 0
            show suppFun P v ≤ h v + θ * max (δ v) 0
            simp only [hh]; nlinarith)
        hε₁
      refine eventually_nhdsGT_of_forall hθ₁ fun θ hθ hθθ₁ => ?_
      rw [ite_eq_left hposδ, ite_eq_right hnot, sub_zero]
      have hsl := slab_upper hu1 (hslabm u θ)
        ((hQpc θ).inter_right (isClosed_le continuous_const (hcont_u u)))
        (a := h u) (b := h u + θ * δ u) (by nlinarith)
        (fun x hx => ⟨hx.2.1, hx.2.2, hx.1, hx.2.1.le⟩)
      have hl := hlim θ hθ hθθ₁
      have hA' : volume.real (tailE '' (rotTo u '' face P u)) = A u := rfl
      rw [hA'] at hl
      have hθδ : 0 ≤ θ * δ u := mul_nonneg hθ.le hposδ.le
      calc volume.real (slab u θ)
          ≤ (h u + θ * δ u - h u) * volume.real (tailE '' (rotTo u '' C' θ)) := hsl
        _ ≤ (h u + θ * δ u - h u) * (A u + ε₁) :=
            mul_le_mul_of_nonneg_left hl (by linarith)
        _ ≤ θ * (δ u * A u) + θ * (|δ u| * ε₁ * ((D.card : ℝ) + 1)) := by
            rw [abs_of_pos hposδ]
            have : 0 ≤ θ * (δ u * ε₁ * (D.card : ℝ)) :=
              mul_nonneg hθ.le (mul_nonneg (mul_nonneg hposδ.le hε₁.le) (Nat.cast_nonneg _))
            nlinarith
  have hall := (eventually_all_finset D).2 hper
  filter_upwards [hall, self_mem_nhdsWithin, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)]
    with θ hθall hθ hθ1
  have hθ' : (0 : ℝ) < θ := hθ
  refine (hmain θ hθ' hθ1.2).trans ?_
  have hsum := Finset.sum_le_sum hθall
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcancel, mul_zero, zero_add]
    at hsum
  have hbound : θ * ∑ u ∈ D, |δ u| * ε₁ * ((D.card : ℝ) + 1) ≤ ε * θ := by
    have e1 : ∑ u ∈ D, |δ u| * ε₁ * ((D.card : ℝ) + 1) = ε₁ * C := by
      rw [hC, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [e1, hε₁def, div_mul_eq_mul_div, mul_comm θ]
    refine mul_le_mul_of_nonneg_right ?_ hθ'.le
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-! ### Minkowski uniqueness for opposite faces -/

theorem rpow_inv_le_rpow_inv_iff {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ (1 / N : ℝ) ≤ b ^ (1 / N : ℝ) ↔ a ≤ b := by
  have hNpos : (0 : ℝ) < 1 / N := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  exact Real.rpow_le_rpow_iff ha hb hNpos

/-- Bernoulli: `(a + t)^N ≥ a^N + N a^{N-1} t` for `a > 0`, `t ≥ 0`. -/
theorem pow_add_ge {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (N : ℕ) :
    a ^ N + N * a ^ (N - 1) * t ≤ (a + t) ^ N := by
  have h := one_add_mul_le_pow (a := t / a) (by have := div_nonneg ht ha.le; linarith) N
  have h2 : a ^ N * (1 + N * (t / a)) ≤ a ^ N * (1 + t / a) ^ N :=
    mul_le_mul_of_nonneg_left h (pow_nonneg ha.le N)
  have e : a * (1 + t / a) = a + t := by field_simp
  rw [← mul_pow, e] at h2
  refine le_trans (le_of_eq ?_) h2
  rcases N with _ | k
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    field_simp

/-- Minkowski uniqueness for opposite faces, when `0 ∈ int P`: `-P` is a translate of `P`. -/
theorem neg_eq_translate_of_faceArea_even (hn : 1 ≤ n) {V : Finset (E^(n + 1))} {r : ℝ}
    (hr : 0 < r) (hball : ball (0 : E^(n + 1)) r ⊆ convexHull ℝ (V : Set (E^(n + 1))))
    (heven : ∀ u : E^(n + 1), ‖u‖ = 1 →
      faceArea (convexHull ℝ (V : Set (E^(n + 1)))) u =
        faceArea (convexHull ℝ (V : Set (E^(n + 1)))) (-u)) :
    ∃ w : E^(n + 1), (-1 : ℝ) • convexHull ℝ (V : Set (E^(n + 1))) =
      (fun x => x + w) '' convexHull ℝ (V : Set (E^(n + 1))) := by
  have hfv := fun {ε : ℝ} (hε : 0 < ε) => first_variation hr hball heven hε
  obtain ⟨P, hPdef⟩ : ∃ P, P = convexHull ℝ (V : Set (E^(n + 1))) := ⟨_, rfl⟩
  rw [← hPdef] at hball hfv ⊢
  have hN : 1 ≤ n + 1 := by omega
  have hPc : IsCompact P := hPdef ▸ V.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hPcv : Convex ℝ P := hPdef ▸ convex_convexHull ℝ _
  have hPb : IsConvexBody P :=
    ⟨hPc, hPcv, ⟨0, interior_maximal hball isOpen_ball (mem_ball_self hr)⟩⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : Set (E^(n + 1)), Q = (-1 : ℝ) • P := ⟨_, rfl⟩
  rw [← hQdef] at hfv ⊢
  have hQb : IsConvexBody Q := hQdef ▸ hPb.smul (by norm_num)
  have hQv : volume.real Q = volume.real P := by
    rw [hQdef, volume_real_smul, abs_neg, abs_one, one_pow, one_mul]
  have hvP := hPb.volume_real_pos
  set k : ℝ := 1 / ((n + 1 : ℕ) : ℝ) with hk
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = volume.real P ^ k := ⟨_, rfl⟩
  have ha0 : 0 < a := ha ▸ Real.rpow_pos_of_pos hvP _
  have haN : a ^ (n + 1) = volume.real P := by rw [ha]; exact rpow_inv_pow_eq hvP.le hN
  obtain ⟨M2, hM2⟩ : ∃ M2 : Set (E^(n + 1)), M2 = (1 - 1 / 2 : ℝ) • P + (1 / 2 : ℝ) • Q :=
    ⟨_, rfl⟩
  have hM2b : IsConvexBody M2 := hM2 ▸ hPb.combo hQb (by norm_num)
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = volume.real M2 ^ k := ⟨_, rfl⟩
  -- lower bound
  have hge : a ≤ b := by
    have := bm_ineq (n + 1) hN P Q hPb hQb (1 / 2) (by norm_num) (by norm_num)
    rw [hQv, ← hM2, ← hk, ← ha, ← hb] at this
    linarith
  -- upper bound
  have hle : b ≤ a := by
    by_contra hlt
    push Not at hlt
    have hcoef : 0 < ((n + 1 : ℕ) : ℝ) * a ^ (n + 1 - 1) * (b - a) := by
      have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hN
      have h2 := pow_pos ha0 (n + 1 - 1)
      have h3 : 0 < b - a := by linarith
      exact mul_pos (mul_pos h1 h2) h3
    obtain ⟨s, hs, hs0⟩ := ((hfv hcoef).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
    have hs1 : 0 < 2 * s := by linarith [hs0.1]
    have hs2 : 2 * s < 1 := by linarith [hs0.2]
    have hset : (1 - s) • P + s • Q = (1 - 2 * s) • P + (2 * s) • M2 := by
      rw [hM2, smul_add, smul_smul, smul_smul, ← add_assoc,
        ← hPcv.add_smul (by linarith : (0 : ℝ) ≤ 1 - 2 * s)
          (by nlinarith : (0 : ℝ) ≤ 2 * s * (1 - 1 / 2)),
        show (1 : ℝ) - 2 * s + 2 * s * (1 - 1 / 2) = 1 - s by ring,
        show 2 * s * (1 / 2 : ℝ) = s by ring]
    have hbm := bm_ineq (n + 1) hN P M2 hPb hM2b (2 * s) hs1 hs2
    rw [← hset, ← hk, ← ha, ← hb] at hbm
    have hMs : IsConvexBody ((1 - s) • P + s • Q) := hPb.combo hQb (by linarith [hs0.2])
    have hvMs := hMs.volume_real_pos
    have hpow : ((1 - 2 * s) * a + 2 * s * b) ^ (n + 1) ≤ volume.real ((1 - s) • P + s • Q) := by
      have h1 := pow_le_pow_left₀ (by nlinarith) hbm (n + 1)
      rwa [hk, rpow_inv_pow_eq hvMs.le hN] at h1
    have hbern := pow_add_ge ha0 (by nlinarith : 0 ≤ 2 * s * (b - a)) (n + 1)
    rw [haN] at hbern
    have e : (1 - 2 * s) * a + 2 * s * b = a + 2 * s * (b - a) := by ring
    rw [e] at hpow
    have hs' := hs
    nlinarith
  have hbeq : b = a := le_antisymm hle hge
  have hvM : volume.real M2 = volume.real P := by
    have h1 : b ^ (n + 1) = a ^ (n + 1) := by rw [hbeq]
    rwa [hb, hk, rpow_inv_pow_eq measureReal_nonneg hN, haN] at h1
  -- normalize and apply the equality case
  have hK : IsConvexBody (a⁻¹ • P) := hPb.smul (inv_ne_zero ha0.ne')
  have hL : IsConvexBody (a⁻¹ • Q) := hQb.smul (inv_ne_zero ha0.ne')
  have hKv : volume.real (a⁻¹ • P) = 1 := by
    rw [volume_real_smul, abs_inv, abs_of_pos ha0, inv_pow, haN, inv_mul_cancel₀ hvP.ne']
  have hLv : volume.real (a⁻¹ • Q) = 1 := by
    rw [volume_real_smul, abs_inv, abs_of_pos ha0, inv_pow, haN, hQv, inv_mul_cancel₀ hvP.ne']
  have hMv : volume.real ((1 - 1 / 2 : ℝ) • (a⁻¹ • P) + (1 / 2 : ℝ) • (a⁻¹ • Q)) = 1 := by
    have e : (1 - 1 / 2 : ℝ) • (a⁻¹ • P) + (1 / 2 : ℝ) • (a⁻¹ • Q) = a⁻¹ • M2 := by
      rw [hM2, smul_add, smul_comm a⁻¹ (1 - 1 / 2 : ℝ) P, smul_comm a⁻¹ (1 / 2 : ℝ) Q]
    rw [e, volume_real_smul, abs_inv, abs_of_pos ha0, inv_pow, haN, hvM,
      inv_mul_cancel₀ hvP.ne']
  have heq := bm_eq hn hK hL hKv hLv (by norm_num) (by norm_num) hMv
  obtain ⟨w, hw⟩ : ∃ w, w = bary (a⁻¹ • Q) - bary (a⁻¹ • P) := ⟨_, rfl⟩
  rw [← hw] at heq
  refine ⟨a • w, ?_⟩
  have h1 : Q = a • (a⁻¹ • Q) := by rw [smul_smul, mul_inv_cancel₀ ha0.ne', one_smul]
  rw [h1, heq]
  ext y
  constructor
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    show x + a • w = a • (a⁻¹ • x + w)
    rw [smul_add, smul_smul, mul_inv_cancel₀ ha0.ne', one_smul]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨a⁻¹ • x + w, ⟨a⁻¹ • x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
    show a • (a⁻¹ • x + w) = x + a • w
    rw [smul_add, smul_smul, mul_inv_cancel₀ ha0.ne', one_smul]

/-- **Minkowski uniqueness for opposite faces**: a polytope with nonempty interior whose opposite
faces have equal areas is centrally symmetric. -/
theorem isCentrallySymmetric_of_faceArea_even (hn : 1 ≤ n) {V : Finset (E^(n + 1))}
    (hint : (interior (convexHull ℝ (V : Set (E^(n + 1))))).Nonempty)
    (heven : ∀ u : E^(n + 1), ‖u‖ = 1 →
      faceArea (convexHull ℝ (V : Set (E^(n + 1)))) u =
        faceArea (convexHull ℝ (V : Set (E^(n + 1)))) (-u)) :
    IsCentrallySymmetric (convexHull ℝ (V : Set (E^(n + 1)))) := by
  set P := convexHull ℝ (V : Set (E^(n + 1))) with hPdef
  obtain ⟨p, hp⟩ := hint
  obtain ⟨r, hr, hballp⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
  set f : (E^(n + 1)) → E^(n + 1) := fun x => x - p with hf
  set V' := V.image f with hV'
  have hP' : convexHull ℝ (V' : Set (E^(n + 1))) = f '' P := by
    rw [hV', Finset.coe_image, hPdef]
    have := (AffineEquiv.constVAdd ℝ (E^(n + 1)) (-p)).toAffineMap.image_convexHull
      (V : Set (E^(n + 1)))
    have hfeq : ((AffineEquiv.constVAdd ℝ (E^(n + 1)) (-p)).toAffineMap :
        (E^(n + 1)) → E^(n + 1)) = f := by
      funext x; simp [hf, sub_eq_neg_add]
    rw [hfeq] at this
    exact this.symm
  have hball : ball (0 : E^(n + 1)) r ⊆ convexHull ℝ (V' : Set (E^(n + 1))) := by
    rw [hP']
    intro y hy
    refine ⟨y + p, interior_subset (hballp ?_), by simp [hf]⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right]
    rwa [mem_ball, dist_zero_right] at hy
  have heven' : ∀ u : E^(n + 1), ‖u‖ = 1 →
      faceArea (convexHull ℝ (V' : Set (E^(n + 1)))) u =
        faceArea (convexHull ℝ (V' : Set (E^(n + 1)))) (-u) := by
    intro u hu
    rw [hP', faceArea_translate, faceArea_translate]
    exact heven u hu
  obtain ⟨w, hw⟩ := neg_eq_translate_of_faceArea_even hn hr hball heven'
  refine ⟨p - (1 / 2 : ℝ) • w, fun x hx => ?_⟩
  have hmem : (-1 : ℝ) • (x - p) ∈ (-1 : ℝ) • convexHull ℝ (V' : Set (E^(n + 1))) := by
    rw [hP']
    exact smul_mem_smul_set ⟨x, hx, rfl⟩
  rw [hw, hP'] at hmem
  obtain ⟨_, ⟨z, hz, rfl⟩, hzeq⟩ := hmem
  have hz' : z = 2 • (p - (1 / 2 : ℝ) • w) - x := by
    simp only [hf] at hzeq
    rw [two_nsmul]
    have : z = (-1 : ℝ) • (x - p) - w + p := by rw [← hzeq]; abel
    rw [this]
    module
  rw [← hz']
  exact hz

end RieszBases
