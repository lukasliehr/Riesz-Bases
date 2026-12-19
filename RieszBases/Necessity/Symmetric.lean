module

public import RieszBases.Necessity.Faces
public import RieszBases.Geometry.Minkowski

@[expose] public section

/-!
# Proposition 9.3: central symmetry

* `volume_sec_bot_le_top`: the face inequality for every convex body with a Riesz basis of
  exponentials (by scaling to the normalized case);
* `faceArea_neg_eq`: opposite faces in every direction have the same `(d-1)`-dimensional measure
  (by rotating the direction to `e₀` and applying the inequality in both directions);
* `prop_symmetric`: Proposition 9.3, from Minkowski uniqueness for even face areas
  (`isCentrallySymmetric_of_faceArea_even`).
-/

open MeasureTheory Set Filter Topology Metric
open scoped InnerProductSpace RealInnerProductSpace ENNReal Pointwise

namespace RieszBases

local notation "E^" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-! ### Scaling -/

theorem botE_smul_image {K : Set (E^(n + 1))} (hK : IsConvexBody K) {r : ℝ} (hr : 0 < r) :
    botE ((fun x => r • x) '' K) = r * botE K := by
  have hK' : IsConvexBody ((fun x => r • x) '' K) := by
    rw [Set.image_smul]; exact hK.smul hr.ne'
  obtain ⟨x, hx, hx0⟩ := hK.exists_botE
  refine le_antisymm ?_ ?_
  · have := hK'.botE_le (Set.mem_image_of_mem (fun x => r • x) hx)
    simpa [hx0] using this
  · obtain ⟨y, hy, hy0⟩ := hK'.exists_botE
    obtain ⟨x', hx', rfl⟩ := hy
    rw [← hy0]
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hK.botE_le hx') hr.le

theorem topE_smul_image {K : Set (E^(n + 1))} (hK : IsConvexBody K) {r : ℝ} (hr : 0 < r) :
    topE ((fun x => r • x) '' K) = r * topE K := by
  have hK' : IsConvexBody ((fun x => r • x) '' K) := by
    rw [Set.image_smul]; exact hK.smul hr.ne'
  obtain ⟨x, hx, hx0⟩ := hK.exists_topE
  refine le_antisymm ?_ ?_
  · obtain ⟨y, hy, hy0⟩ := hK'.exists_topE
    obtain ⟨x', hx', rfl⟩ := hy
    rw [← hy0]
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hK.le_topE hx') hr.le
  · have := hK'.le_topE (Set.mem_image_of_mem (fun x => r • x) hx)
    simpa [hx0] using this

theorem sec_smul_image (K : Set (E^(n + 1))) {r : ℝ} (hr : r ≠ 0) (s : ℝ) :
    sec ((fun x => r • x) '' K) (r * s) = r • sec K s := by
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    refine ⟨r⁻¹ • y, ?_, by
      show r • (r⁻¹ • y) = y
      rw [smul_smul, mul_inv_cancel₀ hr, one_smul]⟩
    show consE s (r⁻¹ • y) ∈ K
    have h1 : consE (r * s) y = r • consE s (r⁻¹ • y) := by
      rw [← consE_smul, smul_smul, mul_inv_cancel₀ hr, one_smul]
    have hxy' : r • x = r • consE s (r⁻¹ • y) := by rw [← h1]; exact hxy
    rw [← smul_right_injective _ hr hxy']
    exact hx
  · rintro ⟨y', hy', rfl⟩
    exact ⟨consE s y', hy', (consE_smul r s y').symm⟩

/-- **The face inequality** (`thm:faces`): for a convex body with a Riesz basis of exponentials, the
bottom face in direction `x₀` has at most the measure of the top face. -/
theorem volume_sec_bot_le_top {K : Set (E^(n + 1))} (hK : IsConvexBody K)
    (h : AdmitsRieszBasisOfExponentials K) :
    volume (sec K (botE K)) ≤ volume (sec K (topE K)) := by
  obtain ⟨r, Λ, hr, hZ, hsmall, hrb⟩ :=
    exists_lattice_normalization hK.1 h (ρ := 1 / 8) (by norm_num)
  have hK' : IsConvexBody ((fun x => r • x) '' K) := by
    rw [Set.image_smul]; exact hK.smul hr.ne'
  have hsmall' : ∀ x ∈ (fun x => r • x) '' K, ∀ i, |x i| < 1 / 8 := by
    rintro _ ⟨x, hx, rfl⟩ i
    exact hsmall x hx i
  have hmain := volume_sec_bot_le_top_of_normalized hK' hsmall' hrb hZ
  rw [botE_smul_image hK hr, topE_smul_image hK hr, sec_smul_image K hr.ne',
    sec_smul_image K hr.ne', Measure.addHaar_smul, Measure.addHaar_smul] at hmain
  have hc : ENNReal.ofReal |r ^ Module.finrank ℝ (E^n)| ≠ 0 :=
    (ENNReal.ofReal_pos.2 (abs_pos.2 (pow_ne_zero _ hr.ne'))).ne'
  exact (ENNReal.mul_le_mul_iff_right hc ENNReal.ofReal_ne_top).1 hmain

/-! ### Faces in direction `±e₀` and rotations -/

theorem face_e0_eq {C : Set (E^(n + 1))} (hC : IsConvexBody C) :
    face C e0 = {x | x ∈ C ∧ x 0 = topE C} := by
  ext x
  simp only [face, inner_e0, mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hmax⟩
    refine ⟨hx, le_antisymm (hC.le_topE hx) (csSup_le (hC.nonempty.image _) ?_)⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hmax y hy
  · rintro ⟨hx, htop⟩
    exact ⟨hx, fun y hy => htop ▸ hC.le_topE hy⟩

theorem face_neg_e0_eq {C : Set (E^(n + 1))} (hC : IsConvexBody C) :
    face C (-e0) = {x | x ∈ C ∧ x 0 = botE C} := by
  ext x
  simp only [face, inner_neg_left, inner_e0, neg_le_neg_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨hx, le_antisymm (le_csInf (hC.nonempty.image _) ?_) (hC.botE_le hx)⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hmin y hy
  · rintro ⟨hx, hbot⟩
    exact ⟨hx, fun y hy => hbot ▸ hC.botE_le hy⟩

theorem image_face (O : (E^(n + 1)) ≃ₗᵢ[ℝ] E^(n + 1)) (C : Set (E^(n + 1))) (u : E^(n + 1)) :
    O '' face C u = face (O '' C) (O u) := by
  ext x
  constructor
  · rintro ⟨y, ⟨hy, hmax⟩, rfl⟩
    refine ⟨mem_image_of_mem _ hy, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [O.inner_map_map, O.inner_map_map]
    exact hmax z hz
  · rintro ⟨⟨y, hy, rfl⟩, hmax⟩
    refine ⟨y, ⟨hy, fun z hz => ?_⟩, rfl⟩
    have := hmax (O z) (mem_image_of_mem _ hz)
    rwa [O.inner_map_map, O.inner_map_map] at this

theorem admits_image_isometry (O : (E^(n + 1)) ≃ₗᵢ[ℝ] E^(n + 1)) {C : Set (E^(n + 1))}
    (h : AdmitsRieszBasisOfExponentials C) : AdmitsRieszBasisOfExponentials (O '' C) := by
  have := admits_image_affine O.toContinuousLinearEquiv 0 h
  have e : (fun x => O.toContinuousLinearEquiv x + 0) = O := by
    funext x; simp
  rwa [e] at this

/-- **Corollary `cor:alldirections`**, one inequality. -/
theorem faceArea_neg_le {C : Set (E^(n + 1))} (hC : IsConvexBody C)
    (h : AdmitsRieszBasisOfExponentials C) {u : E^(n + 1)} (hu : ‖u‖ = 1) :
    faceArea C (-u) ≤ faceArea C u := by
  have hOu : rotTo u u = e0 := rotTo_apply hu
  have hOnu : rotTo u (-u) = -e0 := by rw [map_neg, hOu]
  have hC' : IsConvexBody (rotTo u '' C) := hC.image_isometry (rotTo u)
  have hadm := admits_image_isometry (rotTo u) h
  have h1 : faceArea C u = volume (sec (rotTo u '' C) (topE (rotTo u '' C))) := by
    rw [faceArea, image_face, hOu, face_e0_eq hC', IsConvexBody.sec_eq_image]
    rfl
  have h2 : faceArea C (-u) = volume (sec (rotTo u '' C) (botE (rotTo u '' C))) := by
    rw [faceArea_eq (by rwa [norm_neg]) (Or.inr hOnu), image_face, hOnu, face_neg_e0_eq hC',
      IsConvexBody.sec_eq_image]
    rfl
  rw [h1, h2]
  exact volume_sec_bot_le_top hC' hadm

/-- **Corollary `cor:alldirections`**: opposite faces have the same area. -/
theorem faceArea_neg_eq {C : Set (E^(n + 1))} (hC : IsConvexBody C)
    (h : AdmitsRieszBasisOfExponentials C) {u : E^(n + 1)} (hu : ‖u‖ = 1) :
    faceArea C u = faceArea C (-u) := by
  refine le_antisymm ?_ (faceArea_neg_le hC h hu)
  have := faceArea_neg_le hC h (u := -u) (by rwa [norm_neg])
  rwa [neg_neg] at this

/-- **Proposition 9.3.** A polytope `K ⊆ ℝ^d`, `d ≥ 2`, with nonempty interior that admits a Riesz
basis of exponentials is centrally symmetric. -/
theorem prop_symmetric (d : ℕ) (hd : 2 ≤ d) (K : Set (EuclideanSpace ℝ (Fin d)))
    (hP : IsPolytope K) (hint : (interior K).Nonempty)
    (h : AdmitsRieszBasisOfExponentials K) : IsCentrallySymmetric K := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  obtain ⟨V, rfl⟩ := hP
  have hK : IsConvexBody (convexHull ℝ (V : Set (E^(n + 1)))) :=
    ⟨V.finite_toSet.isCompact_convexHull ℝ, convex_convexHull ℝ (V : Set (E^(n + 1))), hint⟩
  exact isCentrallySymmetric_of_faceArea_even hn hint fun u hu => faceArea_neg_eq hK h hu

end RieszBases
