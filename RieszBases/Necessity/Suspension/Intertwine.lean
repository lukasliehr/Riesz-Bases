module

public import RieszBases.Necessity.Suspension.Swap
public import RieszBases.Necessity.Suspension.Action
public import RieszBases.Necessity.Suspension.Shift

@[expose] public section

/-!
# The scalar-coefficient model of the suspension

The product identification sends the spectral translation of every mode to
the twisted Koopman shift. Completeness of the modes extends this identity
to all vectors.
-/

open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal

noncomputable section

namespace RieszBases.Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)
local notation "T^" n => UnitAddTorus (Fin n)

variable {n : ℕ}

theorem eq_on_modes {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (R : UnitaryRepZd (n+2) H) {A B : Space H →L[ℂ] F}
    (h : ∀ k x, A (mode R k x) = B (mode R k x)) : A = B := by
  apply adjoint.injective
  refine ContinuousLinearMap.ext fun y => sub_eq_zero.mp (mode_complete R ?_)
  intro k x
  rw [inner_sub_right, adjoint_inner_right, adjoint_inner_right, h, sub_self]

namespace Data

variable (D : Data n)

def U : D.G ≃ₗᵢ[ℂ] D.W := roll D.ν (Tail n)

theorem coeFn_U (x : D.G) (i : Tail n) :
    ∀ᵐ s ∂volume, ∀ᵐ a ∂D.ν, D.U x i (s,a) = x s i a :=
  coeFn_roll D.ν (Tail n) i x

set_option maxHeartbeats 600000 in
theorem U_of_shift (v : E^2) (m : Tail n) (x y : D.G)
    (h : ∀ᵐ s ∂volume, y s = D.R.S (pair (carry v s) m) (x (rot v s))) :
    D.U y = D.twist v m (D.U x) := by
  refine lp.ext (funext fun i => Lp.ext ?_)
  rw [twist_apply]
  refine Filter.EventuallyEq.trans ?_ (D.coeFn_koop v m _).symm
  have hm : MeasurableSet {z : D.Y | D.U y i z = D.U x (i-m) (D.act v m z)} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
      ((Lp.stronglyMeasurable _).measurable.comp (D.measurePreserving_act v m).measurable)
  refine (Measure.ae_prod_iff_ae_ae hm).2 ?_
  filter_upwards [h,D.coeFn_U y i,
    (measurePreserving_rot v).quasiMeasurePreserving.ae (D.coeFn_U x (i-m))]
    with s hs hy hx
  let p := pair (carry v s) m
  have hsi : y s i = koopOp D.ν D.inv p (x (rot v s) (i-m)) := by
    rw [hs]
    exact HullTwist.shift_apply D.ν D.inv HullTwist.ridgeIndex p _ i
  filter_upwards [hy, (D.inv p).quasiMeasurePreserving.ae hx,
    coeFn_koopOp D.ν D.inv p (x (rot v s) (i-m))] with a ha hb hc
  change D.U y i (s,a) = D.U x (i-m) (rot v s, hullAct D.c D.γ p a)
  rw [ha,hsi,hc]
  exact hb.symm

/-- Intertwining of the joint spectral phases and the suspended twisted shifts. -/
theorem U_flow (v : E^2) (m : Tail n) (x : D.G) :
    D.U (flow D.R (pack v m) x) = D.twist v m (D.U x) := by
  let V := D.U.toContinuousLinearEquiv.toContinuousLinearMap
  have he : V ∘L flow D.R (pack v m) = D.twist v m ∘L V :=
    eq_on_modes D.R fun k y => D.U_of_shift v m _ _ (coeFn_flow_mode D.R v m k y)
  exact congrArg (fun A : D.G →L[ℂ] D.W => A x) he

/-- The diagonalizing unitary in scalar-coefficient coordinates. -/
def fourier : D.W ≃ₗᵢ[ℂ] lp (Component D.R) 2 := D.U.symm.trans (model D.R)

theorem fourier_twist (v : E^2) (m : Tail n) (x : D.W) (i : Block) :
    D.fourier (D.twist v m x) i =ᵐ[D.R.modelMeasure i.1]
      fun θ => e (pack v m) (freq i.2 θ) * D.fourier x i θ := by
  have h : D.U.symm (D.twist v m x) = flow D.R (pack v m) (D.U.symm x) := by
    apply D.U.injective
    exact (D.U.apply_symm_apply _).trans (((congrArg (fun z : D.W => D.twist v m z)
      (D.U.apply_symm_apply x)).symm).trans (D.U_flow v m (D.U.symm x)).symm)
  exact (congrArg (fun z : D.G => (model D.R z i : (T^(n+2)) → ℂ)) h).eventuallyEq.trans
    (model_flow D.R _ _ i)

end Data

end RieszBases.Suspension
