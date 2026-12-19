module

public import RieszBases.Necessity.Suspension.Action

@[expose] public section

/-!
# The unit vector for the finite corner
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

noncomputable section

namespace RieszBases.Suspension.Data

local notation "E^" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} (D : Data n)

def Ω : D.W := lp.single 2 0 (Lp.const 2 D.μ (1:ℂ))

theorem norm_Ω : ‖D.Ω‖ = 1 := by
  rw [Ω,lp.norm_single (by norm_num),Lp.norm_const _ _ _ (by norm_num),probReal_univ,
    Real.one_rpow,mul_one,norm_one]

theorem twist_single (v : E^2) (m i : Tail n) (f : Lp ℂ 2 D.μ) :
    D.twist v m (lp.single 2 i f) = lp.single 2 (i+m) (D.koop v m f) := by
  exact lpTwist_single (Equiv.subRight m) (fun _ => (D.koop v m).toContinuousLinearMap)
    (fun _ x => ((D.koop v m).norm_map x).le) i f

theorem koop_const (v : E^2) (m : Tail n) (c : ℂ) :
    D.koop v m (Lp.const 2 D.μ c) = Lp.const 2 D.μ c := by
  refine Lp.ext ?_
  have h := Lp.coeFn_const 2 D.μ c
  exact (D.coeFn_koop v m _).trans
    (((D.measurePreserving_act v m).quasiMeasurePreserving.ae_eq_comp h).trans h.symm)

theorem twist_Ω (v : E^2) (m : Tail n) :
    D.twist v m D.Ω = lp.single 2 m (Lp.const 2 D.μ (1:ℂ)) := by
  rw [Ω, D.twist_single,zero_add,D.koop_const]

theorem twist_zero_Ω (v : E^2) : D.twist v 0 D.Ω = D.Ω := D.twist_Ω v 0

end RieszBases.Suspension.Data
