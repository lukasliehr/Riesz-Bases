module

public import RieszBases.Necessity.Suspension.Cuts
public import RieszBases.Necessity.Suspension.Bound
public import RieszBases.Necessity.Suspension.Integral

@[expose] public section

/-!
# Stationary comparison in scalar-coefficient coordinates

This is the product realization of the B1 bound. The same stationary
projection is the integral of a fixed finite sum of masked translations.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

noncomputable section

namespace RieszBases.Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)
local notation "T^" n => UnitAddTorus (Fin n)

variable {n : ℕ}

namespace Data

variable (D : Data n)

def stationary : D.W →L[ℂ] D.W := D.U.conjStarAlgEquiv D.M

theorem stationary_apply (x : D.W) :
    D.stationary x = ∫ t, D.maskedShift t x := by
  have he := D.U_M (D.U.symm x)
  exact he.trans (congrArg (fun y : D.W => ∫ t, D.maskedShift t y) (D.U.apply_symm_apply x))

theorem stationary_proj : IsStarProjection D.stationary where
  isIdempotentElem := by
    change D.U.conjStarAlgEquiv D.M * D.U.conjStarAlgEquiv D.M = _
    exact (map_mul D.U.conjStarAlgEquiv D.M D.M).symm.trans
      (congrArg D.U.conjStarAlgEquiv D.isStarProjection_M.isIdempotentElem.eq)
  isSelfAdjoint := by
    change star (D.U.conjStarAlgEquiv D.M) = _
    exact (map_star D.U.conjStarAlgEquiv D.M).symm.trans
      (congrArg D.U.conjStarAlgEquiv D.isStarProjection_M.isSelfAdjoint.star_eq)

theorem stationary_commute {A : D.W →L[ℂ] D.W}
    (h : ∀ t, Commute A (D.maskedShift t)) : Commute A D.stationary := by
  refine ContinuousLinearMap.ext fun x => ?_
  change A (D.stationary x) = D.stationary (A x)
  rw [D.stationary_apply x, D.stationary_apply (A x),
    ← A.integral_comp_comm (D.integrable_maskedShift x)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  exact congrArg (fun B : D.W →L[ℂ] D.W => B x) (h t).eq

private theorem norm_conj_map {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (V : H ≃ₗᵢ[ℂ] F) (A : H →L[ℂ] H) : ‖V.conjStarAlgEquiv A‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, V.norm_map, ← V.symm.norm_map x]
    exact A.le_opNorm _
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have h := (V.conjStarAlgEquiv A).le_opNorm (V x)
    rwa [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,V.symm_apply_apply,V.norm_map,
      V.norm_map] at h

theorem norm_cut_sub_stationary (B : Set (E^(n+2))) :
    ‖D.cut B - D.stationary‖ = ‖spec D.R B - D.M‖ := by
  exact (congrArg norm (map_sub D.U.conjStarAlgEquiv (spec D.R B) D.M).symm).trans
    (norm_conj_map D.U _)

def GoodPhase (K : Set (E^(n+2))) (a r : ℝ) : Prop :=
  ‖D.cut {x | consE a (consE r D.t) + x ∈ interior K} - D.stationary‖ ≤ gap D.γ

theorem FullGood.product {D : Data n} {K : Set (E^(n+2))} {a r : ℝ}
    (h : D.FullGood K a r) : D.GoodPhase K a r :=
  (D.norm_cut_sub_stationary _).le.trans h

end Data

/-- B1 with a fixed comparison projection on the crossed product. -/
theorem exists_stationary_product {K Λ : Set (E^(n+2))} (hK : Convex ℝ K)
    (hsmall : ∀ x ∈ K, ∀ i, |x i| < 1 / 32)
    (h : IsRieszBasisOfExponentials K Λ)
    (hZ : ∀ ξ ∈ Λ, ∀ i, ∃ m : ℤ, ξ i = m) :
    ∃ D : Data n, ∀ᵐ r : ℝ, ∀ᵐ a : ℝ, |a| < 1 / 16 → |r| < 1 / 16 → D.GoodPhase K a r := by
  refine Exists.imp (fun D hD => ?_) (exists_stationary_joint hK hsmall h hZ)
  filter_upwards [hD] with r hr'
  filter_upwards [hr'] with a ha' ha hr
  exact (ha' ha hr).product

end RieszBases.Suspension
