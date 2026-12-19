module

public import RieszBases.Necessity.FacetReduction

@[expose] public section

/-!
# Normalizing the top section and its transverse direction

Keep the original height coordinate and rotate the section variables so
that the requested normal points in the positive transverse direction.
The desired area occurs at the upper right endpoint and hence, by
central symmetry, at the lower left base phase too.
-/

open Filter Topology Set MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace ENNReal Pointwise

noncomputable section

namespace RieszBases.Ridge

local notation "E^" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

def extendRotation (O : (E^n) ≃ₗᵢ[ℝ] (E^n)) : (E^(n+1)) ≃ₗᵢ[ℝ] (E^(n+1)) where
  toFun x := consE (x 0) (O (tailE x))
  invFun x := consE (x 0) (O.symm (tailE x))
  left_inv x := by simp [consE_tailE]
  right_inv x := by simp [consE_tailE]
  map_add' x y := by rw [PiLp.add_apply,tailE_add,map_add,consE_add]
  map_smul' c x := by
    rw [RingHom.id_apply,PiLp.smul_apply,tailE_smul,map_smul,smul_eq_mul,consE_smul]
  norm_map' x := by
    change ‖consE (x 0) (O (tailE x))‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_consE (consE _ _),consE_apply_zero,tailE_consE,O.norm_map,
      ← norm_sq_eq_consE]

theorem top_rotation (O : (E^n) ≃ₗᵢ[ℝ] (E^n)) (C : Set (E^(n+1))) :
    topE (extendRotation O '' C) = topE C := by
  unfold topE
  rw [image_image]
  rfl

theorem sec_rotation (O : (E^n) ≃ₗᵢ[ℝ] (E^n)) (C : Set (E^(n+1))) (s : ℝ) :
    sec (extendRotation O '' C) s = O '' sec C s := by
  ext y
  constructor
  · rintro ⟨x,hx,h⟩
    have h₀ : x 0 = s := congrArg (fun z : E^(n+1) => z 0) h
    exact ⟨tailE x,by change consE s (tailE x) ∈ C; rwa [← h₀,consE_tailE],
      congrArg tailE h⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨consE s y,hy,rfl⟩

/-- All the lattice and geometric data in one normalized coordinate system. -/
structure Normalized (S : Set (E^(n+1))) (u : E^(n+1)) where
  K : Set (E^(n+2))
  poly : IsPolytope K
  body : IsConvexBody K
  symm : IsCentrallySymmetric K
  small : ∀ x ∈ K, ∀ i, |x i| < 1 / 32
  Λ : Set (E^(n+2))
  basis : IsRieszBasisOfExponentials K Λ
  integral : ∀ ξ ∈ Λ, ∀ i, ∃ m : ℤ, ξ i = m
  sectionBody : IsConvexBody (sec K (topE K))
  scale : ℝ
  pos : 0 < scale
  right : volume.real (sec (sec K (topE K)) (topE (sec K (topE K)))) =
    scale * (faceArea S u).toReal
  left : volume.real (sec (sec K (topE K)) (botE (sec K (topE K)))) =
    scale * (faceArea S (-u)).toReal

theorem normalize {C : Set (E^(n+2))} (hp : IsPolytope C)
    (hi : (interior C).Nonempty) (hs : IsCentrallySymmetric C)
    (hb : AdmitsRieszBasisOfExponentials C)
    (ht : (interior (sec C (topE C))).Nonempty) {u : E^(n+1)} (hu : ‖u‖ = 1) :
    Nonempty (Normalized (sec C (topE C)) u) := by
  let S := sec C (topE C)
  let O := rotTo u
  let A := extendRotation O
  let B := A '' C
  let R := O '' S
  have hc : IsConvexBody C := ⟨hp.isCompact,hp.convex,hi⟩
  have hS : IsConvexBody S := ⟨hc.sec_isCompact _,hc.sec_convex _,ht⟩
  have hR : IsConvexBody R := hS.image_isometry O
  have hB : IsConvexBody B := hc.image_isometry A
  have hpB : IsPolytope B := hp.image_linear A.toLinearEquiv.toLinearMap
  have hsB : IsCentrallySymmetric B := hs.image_linear A.toLinearEquiv.toLinearMap
  have he : sec B (topE B) = R := by
    unfold B A
    rw [top_rotation,sec_rotation]
  obtain ⟨r,Λ,hr,hZ,hsmall,hrb⟩ :=
    exists_lattice_normalization hB.1 (admits_image_isometry A hb) (ρ := 1 / 32) (by norm_num)
  let K := (fun x => r • x) '' B
  have hK : IsConvexBody K := by
    unfold K; rw [Set.image_smul]; exact hB.smul hr.ne'
  have htK : sec K (topE K) = (fun y => r • y) '' R := by
    unfold K
    rw [topE_smul_image hB hr,sec_smul_image B hr.ne',he,Set.image_smul]
  have hrot : O u = e0 := rotTo_apply hu
  have hneg : O (-u) = -e0 := by rw [map_neg,hrot]
  have har : faceArea S u = volume (sec R (topE R)) := by
    rw [faceArea_eq hu (Or.inl hrot),image_face,hrot,face_e0_eq hR,IsConvexBody.sec_eq_image]
    rfl
  have hal : faceArea S (-u) = volume (sec R (botE R)) := by
    rw [faceArea_eq (by rwa [norm_neg]) (Or.inr hneg),image_face,hneg,face_neg_e0_eq hR,
      IsConvexBody.sec_eq_image]
    rfl
  let f := r • (LinearMap.id : (E^(n+2)) →ₗ[ℝ] (E^(n+2)))
  refine ⟨⟨K,hpB.image_linear f,hK,hsB.image_linear f,?_,Λ,hrb,hZ,?_,
    |r ^ Module.finrank ℝ (E^n)|,abs_pos.mpr (pow_ne_zero _ hr.ne'),?_,?_⟩⟩
  · rintro _ ⟨x,hx,rfl⟩ i
    exact hsmall x hx i
  · rw [htK,Set.image_smul]
    exact hR.smul hr.ne'
  · change _ = _ * (faceArea S u).toReal
    rw [htK,topE_smul_image hR hr,sec_smul_image R hr.ne',har,measureReal_def,
      Measure.addHaar_smul, ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]
  · change _ = _ * (faceArea S (-u)).toReal
    rw [htK,botE_smul_image hR hr,sec_smul_image R hr.ne',hal,measureReal_def,
      Measure.addHaar_smul, ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]

end RieszBases.Ridge
