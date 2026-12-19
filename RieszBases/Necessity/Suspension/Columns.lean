module

public import RieszBases.Necessity.Suspension.Patches
public import RieszBases.Necessity.Suspension.Tail
public import RieszBases.Toolkit.ExchangeDefects

@[expose] public section

/-!
# Endpoint columns for a single base phase

For a point in the first two spectral coordinates and a tail section, the
column from the joint invariant corner has the endpoint projection as its
range projection. Its squared norm on the vacuum is the product of the
section volume and the measure of the maximal eigenfunction support.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

noncomputable section

namespace RieszBases.Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)

private theorem column_range {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A E F : H →L[ℂ] H} (hE : IsStarProjection E) (hF : IsStarProjection F)
    (h : Commute (A * E * star A) F) :
    (F * A * E) * star (F * A * E) = (A * E * star A) * F := by
  calc
    _ = F * (A * (E * E) * star A) * F := by
      simp only [star_mul, hF.isSelfAdjoint.star_eq, hE.isSelfAdjoint.star_eq, mul_assoc]
    _ = _ := by rw [hE.isIdempotentElem.eq,← h.eq,mul_assoc,hF.isIdempotentElem.eq]

namespace Data

variable {n : ℕ} (D : Data n)

theorem cut_commute {B C : Set (E^(n+2))} (hB : MeasurableSet B) (hC : MeasurableSet C) :
    Commute (D.cut B) (D.cut C) :=
  (D.cut_mul hB hC).trans ((congrArg D.cut (inter_comm B C)).trans (D.cut_mul hC hB).symm)

theorem cut_null {B : Set (E^(n+2))} (hB : MeasurableSet B)
    (hnull : ∀ a r : ℝ, volume {y | consE a (consE r y) ∈ B} = 0) : D.cut B = 0 :=
  (congrArg D.U.conjStarAlgEquiv (D.spec_null hB hnull)).trans (by
    refine ContinuousLinearMap.ext fun x => ?_
    exact map_zero D.U)

theorem norm_cut_tail_single (i : Tail n) (f : Lp ℂ 2 D.μ)
    {B : Set (E^n)} (hB : MeasurableSet B) (hc : B ⊆ cCube n) :
    ‖D.cut (tailSet B) (lp.single 2 i f)‖ ^ 2 = volume.real B * ‖f‖ ^ 2 := by
  rw [cut_apply,D.U.norm_map]
  exact D.norm_tail_of_single_cube (D.U.apply_symm_apply _) hB hc

def endpoint (z : E^2) (B : Set (E^n)) : D.W →L[ℂ] D.W :=
  D.point z * D.cut (tailSet B)

theorem endpoint_eq (z : E^2) {B : Set (E^n)} (hB : MeasurableSet B) :
    D.endpoint z B = D.cut (pointSet n z ∩ tailSet B) :=
  D.cut_mul (measurableSet_pointSet z) (measurable_tails hB)

theorem endpoint_proj (z : E^2) {B : Set (E^n)} (hB : MeasurableSet B) :
    IsStarProjection (D.endpoint z B) := by
  rw [D.endpoint_eq z hB]
  exact D.isStarProjection_cut ((measurableSet_pointSet z).inter (measurable_tails hB))

def column (z : E^2) (B : Set (E^n)) : D.W →L[ℂ] D.W :=
  D.cut (tailSet B) * (D.pointPatch z).op * D.joint

theorem column_joint (z : E^2) (B : Set (E^n)) : D.column z B * D.joint = D.column z B := by
  unfold column
  rw [mul_assoc, D.joint_proj.isIdempotentElem.eq]

theorem column_range (z : E^2) {B : Set (E^n)} (hB : MeasurableSet B) :
    D.column z B * star (D.column z B) = D.endpoint z B := by
  let A := (D.pointPatch z).op
  let F := D.cut (tailSet B)
  have he : Commute (D.point z) F :=
    D.cut_commute (measurableSet_pointSet z) (measurable_tails hB)
  have hc : Commute (A * D.joint * star A) F :=
    (congrArg (fun T => Commute T F) (D.point_factor z)).mp he
  exact (Suspension.column_range D.joint_proj
    (D.isStarProjection_cut (measurable_tails hB)) hc).trans
    (congrArg (fun T => T * F) (D.point_factor z).symm)

theorem norm_column_Ω (z : E^2) {B : Set (E^n)} (hB : MeasurableSet B) (hc : B ⊆ cCube n) :
    ‖D.column z B D.Ω‖ ^ 2 = D.μ.real (D.pointPatch z).set * volume.real B := by
  change ‖D.cut (tailSet B) ((D.pointPatch z).op (D.joint D.Ω))‖ ^ 2 = _
  rw [D.joint_Ω,(D.pointPatch z).op_Ω,D.norm_cut_tail_single _ _ hB hc,
    Patch.norm_vec_sq,mul_comm]

theorem norm_column_zero_Ω {B : Set (E^n)} (hB : MeasurableSet B) (hc : B ⊆ cCube n) :
    ‖D.column 0 B D.Ω‖ ^ 2 = volume.real B := by
  rw [D.norm_column_Ω 0 hB hc,D.pointPatch_zero_set,probReal_univ,one_mul]

theorem small_endpoint {M : StarSubalgebra ℂ (D.W →L[ℂ] D.W)}
    (h : Cancellation.Corner M D.Ω D.joint)
    (z : E^2) {B : Set (E^n)} (hB : MeasurableSet B) (hm : D.column z B ∈ M) :
    Cancellation.Small M D.Ω (D.endpoint z B) := by
  rw [← D.column_range z hB]
  exact h.small_column hm (D.column_joint z B)

end Data

end RieszBases.Suspension
