module

public import RieszBases.Necessity.Suspension.Wrap
public import RieszBases.Necessity.Suspension.Intertwine
public import RieszBases.Necessity.Suspension.Average

@[expose] public section

/-!
# Integral formula for stationary occupancy

The finite sum of masked shifts has continuous orbits, although the individual
masks can jump across the seams of the centered unit square. Its integral is
the stationary projection in product coordinates.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

noncomputable section

namespace RieszBases.Suspension.Data

local notation "T^" n => UnitAddTorus (Fin n)

variable {n : ℕ} (D : Data n)

set_option maxHeartbeats 600000 in
theorem U_onValues_rotate (t : T^2) (x : D.G) :
    D.U (onValues (HullTwist.occ D.ν n) (rotate t x)) = D.maskedShift t (D.U x) := by
  let A := HullTwist.occ D.ν n
  let y := onValues A (rotate t x)
  refine lp.ext (funext fun i => Lp.ext ?_)
  refine Filter.EventuallyEq.trans ?_ (D.coeFn_maskedShift t (D.U x) i).symm
  have hm : MeasurableSet {z : D.Y | D.U y i z =
      D.occupied.indicator 1 z * D.U x i (z.1+t,z.2)} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
      ((measurable_one.indicator D.measurableSet_occupied).mul
        ((Lp.stronglyMeasurable _).measurable.comp
          ((measurable_fst.add_const t).prodMk measurable_snd)))
  refine (Measure.ae_prod_iff_ae_ae hm).2 ?_
  filter_upwards [D.coeFn_U y i, coeFn_onValues A (rotate t x), coeFn_rotate t x,
    (measurePreserving_add_right volume t).quasiMeasurePreserving.ae (D.coeFn_U x i)]
    with s hs ha hb hx
  have he : y s i = indL2 D.ν (zeroSet D.c D.γ) (x (s+t) i) := by
    change onValues A (rotate t x) s i = _
    rw [ha,hb]
    rfl
  filter_upwards [hs,hx,
    coeFn_indL2 (B := zeroSet D.c D.γ) (measurableSet_coord 0) (x (s+t) i)] with a h₁ h₂ h₃
  change D.U y i (s,a) = D.occupied.indicator 1 (s,a) * D.U x i (s+t,a)
  rw [h₁,he,h₃,h₂]
  by_cases h : a ∈ zeroSet D.c D.γ <;> simp [occupied,h]

theorem continuous_maskedShift (x : D.W) : Continuous fun t => D.maskedShift t x := by
  obtain ⟨y,rfl⟩ := D.U.surjective x
  have he : (fun t => D.maskedShift t (D.U y)) =
      fun t => D.U (onValues (HullTwist.occ D.ν n) (rotate t y)) :=
    funext fun t => (D.U_onValues_rotate t y).symm
  rw [he]
  exact D.U.continuous.comp ((onValues _).continuous.comp (continuous_rotate y))

theorem integrable_maskedShift (x : D.W) :
    Integrable (fun t => D.maskedShift t x) volume :=
  (D.continuous_maskedShift x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The integral is over one torus of mass one. Each integrand is a sum
over the same nine masks. -/
theorem U_M (x : D.G) : D.U (D.M x) = ∫ t, D.maskedShift t (D.U x) := by
  have he : D.M x = ∫ t, onValues (HullTwist.occ D.ν n) (rotate t x) :=
    lift_constant_integral _ _
  let f := fun t => onValues (HullTwist.occ D.ν n) (rotate t x)
  exact (congrArg D.U he).trans ((D.U.toLinearIsometry.integral_comp_comm
    (μ := volume) f).symm.trans (integral_congr_ae (ae_of_all _ fun t =>
      D.U_onValues_rotate t x)))

end RieszBases.Suspension.Data
