module

public import RieszBases.Geometry.HRep

@[expose] public section

/-!
# Slab estimates in rotated coordinates

For a unit vector `u` we use the rotation `rotTo u` (`u ↦ e₀`) and the tail map:
* `slab_upper`: a measurable set in the slab `a < ⟪u, x⟫ ≤ b` inside a compact set `C` has measure
  at most `(b - a) · |tail (O_u C)|`;
* `limit_tail`: if compact sets `C θ` decrease to `C₀` as `θ ↓ 0`, then
  `|tail (O_u (C θ))| ≤ |tail (O_u C₀)| + ε` for small `θ > 0`;
* `pyramid_lower`: for a convex set `P ∋ 0` with `h = h_P(u) > 0`, the cap
  `{x ∈ P | ⟪u, x⟫ > h - δ}` has measure at least `δ (1 - δ/h)^n · A(P, u)`;
* `faceArea_inter_eq_zero`: the tail of `O_u (F_u ∩ F_v)` is null if `v ≠ ±u`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped InnerProductSpace RealInnerProductSpace ENNReal Pointwise

namespace RieszBases

local notation "E^" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

theorem measurableSet_image_rot (u : E^(n + 1)) {S : Set (E^(n + 1))} (hS : MeasurableSet S) :
    MeasurableSet (rotTo u '' S) :=
  ((rotTo u).toHomeomorph.toMeasurableEquiv.measurableSet_image).2 hS

theorem volume_tail_rot_lt_top (u : E^(n + 1)) {C : Set (E^(n + 1))} (hC : IsCompact C) :
    volume (tailE '' (rotTo u '' C)) < ∞ :=
  ((hC.image (rotTo u).continuous).image continuous_tailE).measure_lt_top

/-- **Upper slab estimate.** -/
theorem slab_upper {u : E^(n + 1)} (hu : ‖u‖ = 1) {S C : Set (E^(n + 1))} (hS : MeasurableSet S)
    (hC : IsCompact C) {a b : ℝ} (hab : a ≤ b)
    (hsub : ∀ x ∈ S, a < ⟪u, x⟫ ∧ ⟪u, x⟫ ≤ b ∧ x ∈ C) :
    volume.real S ≤ (b - a) * volume.real (tailE '' (rotTo u '' C)) := by
  have hO := rotTo_apply hu
  have h1 : volume (rotTo u '' S) ≤ ENNReal.ofReal (b - a) * volume (tailE '' (rotTo u '' C)) := by
    refine volume_le_of_subset_slab (measurableSet_image_rot u hS) ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [rot_coord0 hO]
      exact ⟨(hsub x hx).1, (hsub x hx).2.1⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨rotTo u x, ⟨x, (hsub x hx).2.2, rfl⟩, rfl⟩
  rw [volume_image_linearIsometryEquiv] at h1
  have hfin := volume_tail_rot_lt_top u hC
  rw [measureReal_def, measureReal_def, ← ENNReal.toReal_ofReal (sub_nonneg.2 hab),
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) h1

/-- **Continuity from above** for the tails of decreasing compact sets. -/
theorem limit_tail (u : E^(n + 1)) {C : ℝ → Set (E^(n + 1))} {C₀ : Set (E^(n + 1))}
    (hC : ∀ θ, 0 < θ → IsCompact (C θ)) (hmono : ∀ θ θ', 0 < θ → θ ≤ θ' → C θ ⊆ C θ')
    (hinter : ∀ x, (∀ θ, 0 < θ → x ∈ C θ) ↔ x ∈ C₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ₁ > 0, ∀ θ, 0 < θ → θ ≤ θ₁ →
      volume.real (tailE '' (rotTo u '' C θ)) ≤ volume.real (tailE '' (rotTo u '' C₀)) + ε := by
  set Cj : ℕ → Set (E^(n + 1)) := fun j => rotTo u '' C (1 / ((j : ℝ) + 1)) with hCj
  have hpos : ∀ j : ℕ, (0 : ℝ) < 1 / ((j : ℝ) + 1) := fun j => by positivity
  have hCjc : ∀ j, IsCompact (Cj j) := fun j => (hC _ (hpos j)).image (rotTo u).continuous
  have hanti : Antitone Cj := by
    intro i j hij
    refine image_mono (hmono _ _ (hpos j) ?_)
    gcongr
  have hinter' : (⋂ j, Cj j) = rotTo u '' C₀ := by
    ext y
    simp only [mem_iInter, hCj]
    constructor
    · intro hy
      refine ⟨(rotTo u).symm y, (hinter _).1 fun θ hθ => ?_, by simp⟩
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt hθ
      obtain ⟨x, hx, hxy⟩ := hy j
      have : x = (rotTo u).symm y := by rw [← hxy]; simp
      rw [← this]
      exact hmono _ _ (hpos j) hj.le hx
    · rintro ⟨x, hx, rfl⟩ j
      exact ⟨x, (hinter x).2 hx _ (hpos j), rfl⟩
  have hlim := tendsto_volume_image_iInter hCjc hanti continuous_tailE
  rw [hinter'] at hlim
  have hC0 : IsCompact C₀ := by
    have : C₀ = ⋂ j, (rotTo u).symm '' Cj j := by
      ext x
      simp only [mem_iInter, hCj, image_image, LinearIsometryEquiv.symm_apply_apply, image_id']
      exact ⟨fun hx j => (hinter x).2 hx _ (hpos j), fun hx => (hinter x).1 fun θ hθ => by
        obtain ⟨j, hj⟩ := exists_nat_one_div_lt hθ
        exact hmono _ _ (hpos j) hj.le (hx j)⟩
    rw [this]
    exact IsCompact.of_isClosed_subset ((hCjc 0).image (rotTo u).symm.continuous)
      (isClosed_iInter fun j => ((hCjc j).image (rotTo u).symm.continuous).isClosed)
      (iInter_subset _ 0)
  have hfin := volume_tail_rot_lt_top u hC0
  have hev : ∀ᶠ j in atTop, volume (tailE '' Cj j) <
      volume (tailE '' (rotTo u '' C₀)) + ENNReal.ofReal ε :=
    hlim.eventually (gt_mem_nhds (ENNReal.lt_add_right hfin.ne (by simpa using hε)))
  obtain ⟨j, hj⟩ := hev.exists
  refine ⟨1 / ((j : ℝ) + 1), hpos j, fun θ hθ hθj => ?_⟩
  have h1 : volume (tailE '' (rotTo u '' C θ)) ≤ volume (tailE '' Cj j) :=
    measure_mono (image_mono (image_mono (hmono _ _ hθ hθj)))
  rw [measureReal_def, measureReal_def, ← ENNReal.toReal_ofReal hε.le, ← ENNReal.toReal_add hfin.ne
    ENNReal.ofReal_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin.ne, ENNReal.ofReal_ne_top⟩)
    (h1.trans hj.le)

/-- The face of a compact set is its intersection with the supporting half-space. -/
theorem face_eq_inter {C : Set (E^(n + 1))} (hC : IsCompact C) (u : E^(n + 1)) :
    face C u = C ∩ {x | suppFun C u ≤ ⟪u, x⟫} := by
  ext x
  constructor
  · rintro ⟨hx, hmax⟩
    refine ⟨hx, ?_⟩
    show suppFun C u ≤ ⟪u, x⟫
    exact suppFun_le ⟨x, hx⟩ u hmax
  · rintro ⟨hx, hle⟩
    exact ⟨hx, fun y hy => (le_suppFun hC u hy).trans hle⟩

/-- **Pyramid lower bound.** -/
theorem pyramid_lower {u : E^(n + 1)} (hu : ‖u‖ = 1) {P : Set (E^(n + 1))} (hPc : IsCompact P)
    (hPcv : Convex ℝ P) (h0 : (0 : E^(n + 1)) ∈ P) (hh : 0 < suppFun P u) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδh : δ ≤ suppFun P u) :
    δ * (1 - δ / suppFun P u) ^ n * (faceArea P u).toReal ≤
      volume.real (P ∩ {x | suppFun P u - δ < ⟪u, x⟫}) := by
  set h := suppFun P u with hdef
  set O := rotTo u with hOdef
  have hO := rotTo_apply hu
  set D := tailE '' (O '' face P u) with hD
  have hcone : ∀ s, 0 < s → s ≤ h → ∀ y ∈ D, consE s ((s / h) • y) ∈ O '' P := by
    rintro s hs hsh _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    have hf0 : (O f) 0 = h := by
      rw [rot_coord0 hO]
      exact le_antisymm (le_suppFun hPc u hf.1) (suppFun_le ⟨f, hf.1⟩ u hf.2)
    refine ⟨(s / h) • f, ?_, ?_⟩
    · have := hPcv h0 hf.1 (by
        rw [sub_nonneg, div_le_one hh]; exact hsh : (0 : ℝ) ≤ 1 - s / h)
        (div_nonneg hs.le hh.le) (by ring)
      simpa using this
    · rw [map_smul]
      have hOf : O f = consE h (tailE (O f)) := by rw [← hf0, consE_tailE]
      conv_lhs => rw [hOf]
      rw [← consE_smul, div_mul_cancel₀ s hh.ne']
  have hmeas : MeasurableSet (O '' P) := measurableSet_image_rot u hPc.isClosed.measurableSet
  have hpyr := volume_ge_of_pyramid hmeas hh hδ0 hδh hcone
  have hset : O '' P ∩ {x | h - δ < x 0} = O '' (P ∩ {x | h - δ < ⟪u, x⟫}) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      show h - δ < ⟪u, x⟫
      rw [← rot_coord0 hO]; exact hy
    · rintro ⟨x, ⟨hx, hxu⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      show h - δ < (O x) 0
      rw [rot_coord0 hO]; exact hxu
  rw [hset, volume_image_linearIsometryEquiv] at hpyr
  have hfin : volume (P ∩ {x | h - δ < ⟪u, x⟫}) ≠ ∞ :=
    ne_top_of_le_ne_top hPc.measure_lt_top.ne (measure_mono inter_subset_left)
  have hq : 0 ≤ 1 - δ / h := by rw [sub_nonneg, div_le_one hh]; exact hδh
  calc δ * (1 - δ / h) ^ n * (faceArea P u).toReal
      = (ENNReal.ofReal (δ * (1 - δ / h) ^ n) * faceArea P u).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    _ ≤ volume.real (P ∩ {x | h - δ < ⟪u, x⟫}) := by
        rw [measureReal_def]
        exact ENNReal.toReal_mono hfin hpyr

/-- The tail of `O_u (F_u ∩ F_v)` lies in a hyperplane of `ℝ^n` when `v ≠ ±u`. -/
theorem volume_tail_face_inter {u v : E^(n + 1)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : v ≠ u)
    (huv' : v ≠ -u) {P : Set (E^(n + 1))} (hPc : IsCompact P) :
    volume (tailE '' (rotTo u '' (face P u ∩ face P v))) = 0 := by
  set O := rotTo u with hOdef
  have hO := rotTo_apply hu
  set w := tailE (O v) with hw
  have hw0 : w ≠ 0 := by
    intro h0
    have hc0 : consE 0 (0 : E^n) = 0 := by
      ext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    have hOv : O v = (O v 0) • e0 := by
      conv_lhs => rw [eq_consE (O v)]
      rw [← hw, h0, hc0, add_zero]
    have hn : ‖O v‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hv]
    rw [hOv, norm_smul, norm_e0, mul_one, Real.norm_eq_abs] at hn
    rcases abs_eq (zero_le_one) |>.1 hn with h1 | h1
    · apply huv
      apply O.injective
      rw [hOv, h1, one_smul, hO]
    · apply huv'
      apply O.injective
      rw [hOv, h1, map_neg, hO, neg_one_smul]
  set c := suppFun P v - (O v 0) * suppFun P u with hc
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  set y₀ := (c / ‖w‖ ^ 2) • w with hy₀
  set W : Submodule ℝ (E^n) := (ℝ ∙ w)ᗮ with hW
  have hWtop : W ≠ ⊤ := by
    intro htop
    have : w ∈ W := by rw [htop]; exact Submodule.mem_top
    rw [hW, Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_self_eq_norm_sq] at this
    exact (pow_pos hwn 2).ne' this
  have hsub : tailE '' (O '' (face P u ∩ face P v)) ⊆ (fun y => -y₀ + y) ⁻¹' (W : Set (E^n)) := by
    rintro _ ⟨_, ⟨x, ⟨hxu, hxv⟩, rfl⟩, rfl⟩
    have hxu' : ⟪u, x⟫ = suppFun P u :=
      le_antisymm (le_suppFun hPc u hxu.1) (suppFun_le ⟨x, hxu.1⟩ u hxu.2)
    have hxv' : ⟪v, x⟫ = suppFun P v :=
      le_antisymm (le_suppFun hPc v hxv.1) (suppFun_le ⟨x, hxv.1⟩ v hxv.2)
    have hinner : ⟪v, x⟫ = (O v 0) * ⟪u, x⟫ + ⟪w, tailE (O x)⟫ := by
      have e1 := inner_consE (O v 0) (O x 0) (tailE (O v)) (tailE (O x))
      rw [consE_tailE, consE_tailE] at e1
      rw [← O.inner_map_map v x, e1, rot_coord0 hO x]
    show -y₀ + tailE (O x) ∈ W
    rw [hW, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_add_right, inner_neg_right,
      hy₀, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hwy : ⟪w, tailE (O x)⟫ = c := by
      rw [hc, ← hxv', ← hxu', hinner]; ring
    rw [hwy, div_mul_cancel₀ _ (pow_ne_zero 2 hwn.ne')]
    ring
  refine measure_mono_null hsub ?_
  rw [measure_preimage_add]
  exact Measure.addHaar_submodule volume W hWtop

end RieszBases
