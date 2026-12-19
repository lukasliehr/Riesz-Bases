module

public import RieszBases.Necessity.Suspension.Mode

@[expose] public section

/-!
# The constant projection is a translation average

For finite-measure suspension variables the adjoint of the constant embedding
is integration. Haar translation identifies its range projection with the
average of translations on the torus.
-/

open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal

noncomputable section

namespace RieszBases.Suspension

local notation "T^" n => UnitAddTorus (Fin n)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem adjoint_constant_apply (x : Space H) :
    adjoint (constant (H := H)).toContinuousLinearMap x = ∫ s, x s := by
  refine ext_inner_left ℂ fun y => ?_
  rw [adjoint_inner_right, ← integral_inner ((Lp.memLp x).integrable (by norm_num))]
  change ⟪constant y,x⟫_ℂ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_constant y] with s h
  rw [h]

def rotate (t : T^2) : Space H →ₗᵢ[ℂ] Space H :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_right volume t)

omit [CompleteSpace H] in
theorem coeFn_rotate (t : T^2) (x : Space H) :
    (rotate t x : (T^2) → H) =ᵐ[volume] fun s => x (s+t) :=
  Lp.coeFn_compMeasurePreserving x (measurePreserving_add_right volume t)

omit [CompleteSpace H] in
theorem continuous_rotate (x : Space H) : Continuous fun t => rotate t x := by
  let g : (T^2) → C(T^2,T^2) := fun t => ⟨fun s => s+t,continuous_id.add continuous_const⟩
  have hg : Continuous g := by
    refine ContinuousMap.continuous_of_continuous_uncurry g ?_
    change Continuous fun p : (T^2) × (T^2) => p.2+p.1
    fun_prop
  exact (continuous_const (y := x)).compMeasurePreservingLp hg
    (μ := volume) (fun t => measurePreserving_add_right volume t) (by norm_num)

omit [CompleteSpace H] in
private theorem inner_rotate_integrable (x y : Space H) :
    Integrable (fun p : (T^2) × (T^2) => ⟪y p.1,x (p.1+p.2)⟫_ℂ) (volume.prod volume) := by
  have hx : MemLp (fun p : (T^2) × (T^2) => x (p.1+p.2)) 2 (volume.prod volume) :=
    ((Lp.memLp x).comp_fst volume).comp_measurePreserving (measurePreserving_add_prod volume volume)
  have hy : MemLp (fun p : (T^2) × (T^2) => y p.1) 2 (volume.prod volume) :=
    (Lp.memLp y).comp_fst volume
  exact (hy.norm.integrable_mul hx.norm).mono'
    (hy.aestronglyMeasurable.inner hx.aestronglyMeasurable)
    (ae_of_all _ fun p => norm_inner_le_norm _ _)

theorem integral_rotate (x : Space H) :
    (∫ t, rotate t x) = constant (adjoint constant.toContinuousLinearMap x) := by
  have hi : Integrable (fun t => rotate t x) volume := (continuous_rotate x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [adjoint_constant_apply]
  refine ext_inner_left ℂ fun y => ?_
  rw [← integral_inner hi]
  let F := fun p : (T^2) × (T^2) => ⟪y p.1,x (p.1+p.2)⟫_ℂ
  have hiF : Integrable F (volume.prod volume) := inner_rotate_integrable x y
  calc
    _ = ∫ t, ∫ s, F (s,t) := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      change ⟪y, rotate t x⟫_ℂ = ∫ s, F (s,t)
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_rotate t x] with s h
      rw [h]
    _ = ∫ s, ∫ t, F (s,t) := by rw [← integral_prod_symm _ hiF, integral_prod _ hiF]
    _ = _ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_constant (∫ s, x s)] with s h
      rw [h, ← integral_inner ((Lp.memLp x).integrable (by norm_num))]
      exact integral_add_left_eq_self (fun t => ⟪y s,x t⟫_ℂ) s

def onValues (A : H →L[ℂ] H) : Space H →L[ℂ] Space H := A.compLpL 2 volume

omit [CompleteSpace H] in
theorem coeFn_onValues (A : H →L[ℂ] H) (x : Space H) :
    (onValues A x : (T^2) → H) =ᵐ[volume] fun s => A (x s) :=
  A.coeFn_compLp x

omit [CompleteSpace H] in
theorem onValues_constant (A : H →L[ℂ] H) (x : H) :
    onValues A (constant x) = constant (A x) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_onValues A (constant x),coeFn_constant x,coeFn_constant (A x)]
    with s h₁ h₂ h₃
  rw [h₁,h₂,h₃]

theorem lift_constant_integral (A : H →L[ℂ] H) (x : Space H) :
    lift constant A x = ∫ t, onValues A (rotate t x) := by
  have hi : Integrable (fun t => rotate t x) volume := (continuous_rotate x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [(onValues A).integral_comp_comm hi, integral_rotate, onValues_constant]
  rfl

end RieszBases.Suspension
