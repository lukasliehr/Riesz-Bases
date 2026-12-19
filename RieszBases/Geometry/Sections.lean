module

public import Mathlib

@[expose] public section

/-!
# Sections, rotations and face areas

* `tailE`, `consE`: the splitting `ℝ^{n+1} = ℝ × ℝ^n`, `x = (x 0, tailE x)`;
* `volume_eq_lintegral_sec`: `|S| = ∫ |S_s| ds` for the sections `S_s = {y | consE s y ∈ S}`;
* slab estimates (`volume_le_of_subset_slab`, `volume_ge_of_pyramid`) and continuity from above for
  images of decreasing compact sets (`tendsto_volume_image_iInter`);
* `exists_isometry_to_e0`, `exists_tail_isometry` (a rotation fixing `±e₀` acts on the tail by a
  rotation), and the face area `faceArea C u = |tail (O_u (F_u C))|`.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace ENNReal Pointwise

namespace RieszBases

local notation "E^" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-! ### The splitting `ℝ^{n+1} = ℝ × ℝ^n` -/

/-- The last `n` coordinates of a point of `ℝ^{n+1}`. -/
def tailE (x : E^(n + 1)) : E^n := WithLp.toLp 2 fun i => x i.succ

/-- The point `(s, y)` of `ℝ^{n+1}`. -/
def consE (s : ℝ) (y : E^n) : E^(n + 1) := WithLp.toLp 2 (Fin.cons s fun i => y i)

@[simp] theorem tailE_apply (x : E^(n + 1)) (i : Fin n) : tailE x i = x i.succ := rfl

@[simp] theorem consE_apply_zero (s : ℝ) (y : E^n) : consE s y 0 = s := rfl

@[simp] theorem consE_apply_succ (s : ℝ) (y : E^n) (i : Fin n) : consE s y i.succ = y i := rfl

@[simp] theorem tailE_consE (s : ℝ) (y : E^n) : tailE (consE s y) = y := rfl

theorem consE_tailE (x : E^(n + 1)) : consE (x 0) (tailE x) = x := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

theorem ext_consE {x y : E^(n + 1)} (h0 : x 0 = y 0) (h : tailE x = tailE y) : x = y := by
  rw [← consE_tailE x, ← consE_tailE y, h0, h]

theorem tailE_add (x y : E^(n + 1)) : tailE (x + y) = tailE x + tailE y := rfl

theorem tailE_smul (c : ℝ) (x : E^(n + 1)) : tailE (c • x) = c • tailE x := rfl

theorem tailE_neg (x : E^(n + 1)) : tailE (-x) = -tailE x := rfl

theorem consE_add (s t : ℝ) (y z : E^n) : consE (s + t) (y + z) = consE s y + consE t z := by
  refine ext_consE ?_ ?_ <;> rfl

theorem consE_smul (c s : ℝ) (y : E^n) : consE (c * s) (c • y) = c • consE s y := by
  refine ext_consE ?_ ?_ <;> rfl

/-- `tailE` as a linear map. -/
def tailL : (E^(n + 1)) →ₗ[ℝ] E^n where
  toFun := tailE
  map_add' := tailE_add
  map_smul' := tailE_smul

/-- `tailE` as a continuous linear map. -/
noncomputable def tailCL : (E^(n + 1)) →L[ℝ] E^n := LinearMap.toContinuousLinearMap tailL

@[simp] theorem tailCL_apply (x : E^(n + 1)) : tailCL x = tailE x := rfl

theorem continuous_tailE : Continuous (tailE (n := n)) := tailCL.continuous

theorem continuous_consE : Continuous fun p : ℝ × E^n => consE p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_fst
  · exact (PiLp.continuous_apply 2 _ j).comp continuous_snd

theorem norm_sq_eq_consE (x : E^(n + 1)) : ‖x‖ ^ 2 = x 0 ^ 2 + ‖tailE x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [Real.norm_eq_abs, sq_abs]

theorem inner_consE (s t : ℝ) (y z : E^n) :
    ⟪consE s y, consE t z⟫ = s * t + ⟪y, z⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_succ]
  simp [mul_comm]

/-- The splitting `ℝ^{n+1} ≃ ℝ × ℝ^n` as a measurable equivalence. -/
noncomputable def splitE : (E^(n + 1)) ≃ᵐ ℝ × (E^n) :=
  (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin n → ℝ))))

theorem splitE_symm_apply (p : ℝ × E^n) : splitE.symm p = consE p.1 p.2 := by
  obtain ⟨s, y⟩ := p
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

theorem measurePreserving_splitE :
    MeasurePreserving (splitE (n := n)) volume (volume.prod volume) := by
  refine (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))).trans ?_
  refine (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).trans ?_
  exact (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin n))

theorem measurePreserving_consE :
    MeasurePreserving (fun p : ℝ × E^n => consE p.1 p.2) (volume.prod volume) volume := by
  have h := (measurePreserving_splitE (n := n)).symm
  have : (splitE (n := n)).symm = fun p : ℝ × E^n => consE p.1 p.2 :=
    funext splitE_symm_apply
  rwa [← this]

theorem measurable_consE : Measurable fun p : ℝ × E^n => consE p.1 p.2 :=
  measurePreserving_consE.measurable

/-- The section of `S` at height `s`. -/
def sec (S : Set (E^(n + 1))) (s : ℝ) : Set (E^n) := {y | consE s y ∈ S}

theorem measurableSet_sec {S : Set (E^(n + 1))} (hS : MeasurableSet S) (s : ℝ) :
    MeasurableSet (sec S s) :=
  measurable_consE.comp (measurable_const.prodMk measurable_id) hS

/-- **Tonelli** for sections: `|S| = ∫ |S_s| ds`. -/
theorem volume_eq_lintegral_sec {S : Set (E^(n + 1))} (hS : MeasurableSet S) :
    volume S = ∫⁻ s, volume (sec S s) := by
  rw [← measurePreserving_consE.measure_preimage hS.nullMeasurableSet,
    Measure.prod_apply (measurable_consE hS)]
  rfl

theorem measurable_volume_sec {S : Set (E^(n + 1))} (hS : MeasurableSet S) :
    Measurable fun s => volume (sec S s) :=
  measurable_measure_prodMk_left (measurable_consE hS)

/-! ### Slab estimates -/

/-- A set in a slab `a < x₀ ≤ b` has measure at most `(b - a)` times the measure of its tail. -/
theorem volume_le_of_subset_slab {S : Set (E^(n + 1))} (hS : MeasurableSet S) {T : Set (E^n)}
    {a b : ℝ} (hslab : ∀ x ∈ S, a < x 0 ∧ x 0 ≤ b) (hT : ∀ x ∈ S, tailE x ∈ T) :
    volume S ≤ ENNReal.ofReal (b - a) * volume T := by
  rw [volume_eq_lintegral_sec hS]
  calc ∫⁻ s, volume (sec S s) ≤ ∫⁻ s, (Ioc a b).indicator (fun _ => volume T) s := by
        refine lintegral_mono fun s => ?_
        by_cases hs : s ∈ Ioc a b
        · rw [indicator_of_mem hs]
          refine measure_mono fun y hy => ?_
          have := hT _ hy
          rwa [tailE_consE] at this
        · rw [indicator_of_notMem hs]
          have : sec S s = ∅ := by
            refine eq_empty_of_forall_notMem fun y hy => hs ?_
            have h := hslab _ hy
            rw [consE_apply_zero] at h
            exact h
          rw [this, measure_empty]
    _ = ENNReal.ofReal (b - a) * volume T := by
        rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc, mul_comm]

/-- **Pyramid bound.** If `S` contains the cone `{(s, (s/h) y) | 0 < s ≤ h, y ∈ D}`, then the part
of `S` above height `h - δ` has measure at least `δ (1 - δ/h)^n |D|`. -/
theorem volume_ge_of_pyramid {S : Set (E^(n + 1))} (hS : MeasurableSet S) {D : Set (E^n)}
    {h δ : ℝ} (hh : 0 < h) (hδ0 : 0 ≤ δ) (hδh : δ ≤ h)
    (hcone : ∀ s, 0 < s → s ≤ h → ∀ y ∈ D, consE s ((s / h) • y) ∈ S) :
    ENNReal.ofReal (δ * (1 - δ / h) ^ n) * volume D ≤ volume (S ∩ {x | h - δ < x 0}) := by
  have hm : MeasurableSet (S ∩ {x : E^(n + 1) | h - δ < x 0}) :=
    hS.inter (measurableSet_lt measurable_const
      ((PiLp.continuous_apply 2 _ 0).measurable))
  rw [volume_eq_lintegral_sec hm]
  have hq0 : 0 ≤ 1 - δ / h := by
    rw [sub_nonneg, div_le_one hh]; exact hδh
  calc ENNReal.ofReal (δ * (1 - δ / h) ^ n) * volume D
      = ∫⁻ s, (Ioc (h - δ) h).indicator (fun _ => ENNReal.ofReal ((1 - δ / h) ^ n) * volume D) s := by
        rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc,
          show h - (h - δ) = δ by ring, ENNReal.ofReal_mul hδ0]
        ring
    _ ≤ ∫⁻ s, volume (sec (S ∩ {x | h - δ < x 0}) s) := by
        refine lintegral_mono fun s => ?_
        by_cases hs : s ∈ Ioc (h - δ) h
        · rw [indicator_of_mem hs]
          have hs0 : 0 < s := by
            have := hs.1; linarith
          have hsub : (s / h) • D ⊆ sec (S ∩ {x | h - δ < x 0}) s := by
            rintro _ ⟨y, hy, rfl⟩
            refine ⟨hcone s hs0 hs.2 y hy, ?_⟩
            show h - δ < consE s ((s / h) • y) 0
            rw [consE_apply_zero]
            exact hs.1
          calc ENNReal.ofReal ((1 - δ / h) ^ n) * volume D
              ≤ ENNReal.ofReal (|s / h| ^ n) * volume D := by
                refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
                rw [abs_of_nonneg (div_nonneg hs0.le hh.le)]
                refine pow_le_pow_left₀ hq0 ?_ n
                rw [le_div_iff₀ hh, sub_mul, one_mul, div_mul_cancel₀ _ hh.ne']
                linarith [hs.1]
            _ = volume ((s / h) • D) := by
                rw [Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_pow]
            _ ≤ _ := measure_mono hsub
        · rw [indicator_of_notMem hs]
          exact zero_le

/-! ### Continuity from above for images of decreasing compact sets -/

theorem image_iInter_of_antitone {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] {C : ℕ → Set X} (hC : ∀ j, IsCompact (C j)) (hanti : Antitone C) {f : X → Y}
    (hf : Continuous f) [T2Space Y] : f '' (⋂ j, C j) = ⋂ j, f '' C j := by
  refine Subset.antisymm (image_iInter_subset _ _) fun y hy => ?_
  rw [mem_iInter] at hy
  have hne : (⋂ j, C j ∩ f ⁻¹' {y}).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun j => C j ∩ f ⁻¹' {y}) (fun j => inter_subset_inter (hanti (Nat.le_succ j)) le_rfl)
      (fun j => ?_) ((hC 0).inter_right (isClosed_singleton.preimage hf))
      (fun j => (hC j).isClosed.inter (isClosed_singleton.preimage hf))
    obtain ⟨x, hx, hxy⟩ := hy j
    exact ⟨x, hx, hxy⟩
  obtain ⟨x, hx⟩ := hne
  rw [mem_iInter] at hx
  refine ⟨x, mem_iInter.2 fun j => (hx j).1, ?_⟩
  exact (hx 0).2

theorem tendsto_volume_image_iInter {m k : ℕ} {C : ℕ → Set (E^m)} (hC : ∀ j, IsCompact (C j))
    (hanti : Antitone C) {f : (E^m) → E^k} (hf : Continuous f) :
    Tendsto (fun j => volume (f '' C j)) atTop (𝓝 (volume (f '' ⋂ j, C j))) := by
  rw [image_iInter_of_antitone hC hanti hf]
  refine tendsto_measure_iInter_atTop (fun j => ((hC j).image hf).isClosed.measurableSet.nullMeasurableSet)
    (fun i j hij => image_mono (hanti hij)) ⟨0, ((hC 0).image hf).measure_lt_top.ne⟩

/-! ### Rotations -/

/-- The first unit vector. -/
noncomputable def e0 : E^(n + 1) := EuclideanSpace.single 0 1

theorem e0_apply_zero : (e0 : E^(n + 1)) 0 = 1 := by simp [e0]

theorem norm_e0 : ‖(e0 : E^(n + 1))‖ = 1 := by
  simp [e0]

theorem tailE_e0 : tailE (e0 : E^(n + 1)) = 0 := by
  ext i
  simp [e0, tailE, Fin.succ_ne_zero]

theorem inner_e0 (x : E^(n + 1)) : ⟪e0, x⟫ = x 0 := by
  simp [e0, EuclideanSpace.inner_single_left]

theorem eq_consE (x : E^(n + 1)) : x = (x 0) • e0 + consE 0 (tailE x) := by
  refine ext_consE ?_ ?_
  · simp [e0]
  · rw [tailE_add, tailE_smul, tailE_e0, smul_zero, zero_add, tailE_consE]

/-- Every unit vector is mapped to `e₀` by some linear isometry. -/
theorem exists_isometry_to_e0 {u : E^(n + 1)} (hu : ‖u‖ = 1) :
    ∃ O : (E^(n + 1)) ≃ₗᵢ[ℝ] E^(n + 1), O u = e0 := by
  have hon : Orthonormal ℝ (({0} : Set (Fin (n + 1))).domRestrict fun _ : Fin (n + 1) => u) := by
    refine ⟨fun i => hu, fun i j hij => ?_⟩
    exact absurd (Subtype.ext ((i.2 : (i : Fin (n + 1)) = 0).trans j.2.symm)) hij
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (by simp) (s := {0})
  refine ⟨b.repr, ?_⟩
  have hb0 : b 0 = u := hb 0 rfl
  rw [← hb0, OrthonormalBasis.repr_self]
  rfl

/-- A chosen rotation taking `u` to `e₀` (the identity if `u` is not a unit vector). -/
noncomputable def rotTo (u : E^(n + 1)) : (E^(n + 1)) ≃ₗᵢ[ℝ] E^(n + 1) :=
  if hu : ‖u‖ = 1 then Classical.choose (exists_isometry_to_e0 hu) else LinearIsometryEquiv.refl ℝ _

theorem rotTo_apply {u : E^(n + 1)} (hu : ‖u‖ = 1) : rotTo u u = e0 := by
  rw [rotTo, dite_eq_left hu]
  exact Classical.choose_spec (exists_isometry_to_e0 hu)

/-- A rotation fixing `±e₀` acts on the tail by a rotation. -/
theorem exists_tail_isometry {O : (E^(n + 1)) ≃ₗᵢ[ℝ] E^(n + 1)} (hO : O e0 = e0 ∨ O e0 = -e0) :
    ∃ Q : (E^n) ≃ₗᵢ[ℝ] E^n, ∀ x, tailE (O x) = Q (tailE x) := by
  have hfirst : ∀ y : E^n, O (consE 0 y) 0 = 0 := by
    intro y
    have h1 : ⟪O e0, O (consE 0 y)⟫ = ⟪e0, consE 0 y⟫ := O.inner_map_map _ _
    rw [inner_e0, consE_apply_zero] at h1
    rcases hO with h | h
    · rw [h, inner_e0] at h1; exact h1
    · rw [h, inner_neg_left, inner_e0, neg_eq_zero] at h1; exact h1
  let Q₀ : (E^n) →ₗ[ℝ] E^n :=
    { toFun := fun y => tailE (O (consE 0 y))
      map_add' := fun y z => by
        rw [show consE 0 (y + z) = consE 0 y + consE 0 z by rw [← consE_add, add_zero],
          map_add, tailE_add]
      map_smul' := fun c y => by
        rw [show consE 0 (c • y) = c • consE 0 y by rw [← consE_smul, mul_zero], map_smul,
          tailE_smul]
        rfl }
  have hnorm : ∀ y, ‖Q₀ y‖ = ‖y‖ := by
    intro y
    have h := norm_sq_eq_consE (O (consE 0 y))
    rw [hfirst, LinearIsometryEquiv.norm_map, norm_sq_eq_consE, consE_apply_zero, tailE_consE] at h
    have h2 : ‖Q₀ y‖ ^ 2 = ‖y‖ ^ 2 := by
      change ‖tailE (O (consE 0 y))‖ ^ 2 = ‖y‖ ^ 2
      nlinarith
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
  let Q₁ : (E^n) →ₗᵢ[ℝ] E^n := { Q₀ with norm_map' := hnorm }
  let Q : (E^n) ≃ₗᵢ[ℝ] E^n := Q₁.toLinearIsometryEquiv rfl
  refine ⟨Q, fun x => ?_⟩
  change tailE (O x) = tailE (O (consE 0 (tailE x)))
  conv_lhs => rw [eq_consE x, map_add, map_smul, tailE_add, tailE_smul]
  rcases hO with h | h
  · rw [h, tailE_e0, smul_zero, zero_add]
  · rw [h, tailE_neg, tailE_e0, neg_zero, smul_zero, zero_add]

/-- Linear isometries preserve the (outer) volume of arbitrary sets. -/
theorem volume_image_linearIsometryEquiv {m : ℕ} (Q : (E^m) ≃ₗᵢ[ℝ] E^m) (A : Set (E^m)) :
    volume (Q '' A) = volume A := by
  let e : (E^m) ≃ᵐ E^m := Q.symm.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := Q.symm.measurePreserving
  have h1 : e ⁻¹' A = Q '' A := by
    ext x
    simp only [mem_preimage, mem_image, e]
    constructor
    · intro hx
      exact ⟨Q.symm x, hx, Q.apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      change Q.symm (Q y) ∈ A
      rwa [Q.symm_apply_apply]
  rw [← h1, ← e.map_apply, hmp.map_eq]

theorem volume_tail_image_eq {O O' : (E^(n + 1)) ≃ₗᵢ[ℝ] E^(n + 1)} {u : E^(n + 1)}
    (hO : O u = e0) (hO' : O' u = e0 ∨ O' u = -e0) (X : Set (E^(n + 1))) :
    volume (tailE '' (O' '' X)) = volume (tailE '' (O '' X)) := by
  set R := O.symm.trans O' with hR
  have hRe : R e0 = e0 ∨ R e0 = -e0 := by
    have : O.symm e0 = u := by rw [← hO, LinearIsometryEquiv.symm_apply_apply]
    simp only [hR, LinearIsometryEquiv.trans_apply, this]
    exact hO'
  obtain ⟨Q, hQ⟩ := exists_tail_isometry hRe
  have himg : tailE '' (O' '' X) = Q '' (tailE '' (O '' X)) := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨tailE (O x), ⟨O x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      rw [← hQ]
      simp [hR]
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      refine ⟨O' x, ⟨x, hx, rfl⟩, ?_⟩
      rw [← hQ]
      simp [hR]
  rw [himg]
  exact volume_image_linearIsometryEquiv Q _

/-! ### Faces and face areas -/

/-- The face of `C` in direction `u`: the points of `C` maximizing `⟪u, ·⟫`. -/
def face (C : Set (E^(n + 1))) (u : E^(n + 1)) : Set (E^(n + 1)) :=
  {x | x ∈ C ∧ ∀ y ∈ C, ⟪u, y⟫ ≤ ⟪u, x⟫}

/-- The `n`-dimensional measure of the face `F_u(C)`, computed after a rotation `u ↦ e₀`. -/
noncomputable def faceArea (C : Set (E^(n + 1))) (u : E^(n + 1)) : ℝ≥0∞ :=
  volume (tailE '' (rotTo u '' face C u))

/-- The face area can be computed with any rotation `u ↦ ±e₀`. -/
theorem faceArea_eq {C : Set (E^(n + 1))} {u : E^(n + 1)} (hu : ‖u‖ = 1)
    {O : (E^(n + 1)) ≃ₗᵢ[ℝ] E^(n + 1)} (hO : O u = e0 ∨ O u = -e0) :
    faceArea C u = volume (tailE '' (O '' face C u)) :=
  (volume_tail_image_eq (rotTo_apply hu) hO _).symm

end RieszBases
