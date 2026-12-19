module

public import RieszBases.Necessity.Suspension.Carry
public import RieszBases.Necessity.Suspension.Stationary

@[expose] public section

/-!
# The measure-preserving suspension action on the square times the hull

The cocycle changes only the underlying lattice configuration. The tail
variables are integers throughout and carry the sequence-index twist.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

noncomputable section

namespace RieszBases.Suspension.Data

local notation "E^" n => EuclideanSpace ℝ (Fin n)
local notation "T^" n => UnitAddTorus (Fin n)

variable {n : ℕ} (D : Data n)

abbrev Tail (n : ℕ) := Fin n → ℤ

abbrev Y := (T^2) × Hull D.c D.γ

abbrev μ : Measure D.Y := (volume : Measure (T^2)).prod D.ν

def act (v : E^2) (m : Tail n) (y : D.Y) : D.Y :=
  (rot v y.1, hullAct D.c D.γ (pair (carry v y.1) m) y.2)

theorem act_zero (y : D.Y) : D.act 0 0 y = y := by
  simp only [act, rot_zero, carry_zero, pair_zero, hullAct_zero]

theorem act_add (v w : E^2) (m p : Tail n) (y : D.Y) :
    D.act (v+w) (m+p) y = D.act w p (D.act v m y) := by
  simp only [act, rot_add, carry_add, pair_add]
  rw [add_comm (pair _ _), hullAct_add]

theorem measurePreserving_act (v : E^2) (m : Tail n) :
    MeasurePreserving (D.act v m) D.μ D.μ := by
  let g := fun k : Index × Hull D.c D.γ => hullAct D.c D.γ (pair k.1 m) k.2
  have hg : Measurable g := measurable_from_prod_countable_right
    (fun k => measurable_hullAct (pair k m))
  exact (measurePreserving_rot v).skew_product
    (g := fun s x => hullAct D.c D.γ (pair (carry v s) m) x)
    (hg.comp (((measurable_carry v).comp measurable_fst).prodMk measurable_snd))
    (ae_of_all _ fun s => (D.inv _).map_eq)

theorem act_of_mem (v : E^2) (y : D.Y) (h : tLift 2 y.1 + v ∈ cCube 2) :
    D.act v 0 y = (rot v y.1, y.2) := by
  rw [act,carry_of_mem h,pair_zero,hullAct_zero]

abbrev W := lp (fun _ : Tail n => Lp ℂ 2 D.μ) 2

def koop (v : E^2) (m : Tail n) : Lp ℂ 2 D.μ →ₗᵢ[ℂ] Lp ℂ 2 D.μ :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (D.measurePreserving_act v m)

theorem coeFn_koop (v : E^2) (m : Tail n) (x : Lp ℂ 2 D.μ) :
    (D.koop v m x : D.Y → ℂ) =ᵐ[D.μ] fun y => x (D.act v m y) :=
  Lp.coeFn_compMeasurePreserving x (D.measurePreserving_act v m)

def twist (v : E^2) (m : Tail n) : D.W →L[ℂ] D.W :=
  lpTwist (Equiv.subRight m) (fun _ => (D.koop v m).toContinuousLinearMap)
    (fun _ x => ((D.koop v m).norm_map x).le)

theorem twist_apply (v : E^2) (m : Tail n) (x : D.W) (i : Tail n) :
    D.twist v m x i = D.koop v m (x (i-m)) := rfl

theorem norm_twist (v : E^2) (m : Tail n) (x : D.W) :
    ‖D.twist v m x‖ = ‖x‖ :=
  norm_lpTwist (Equiv.subRight m) (fun _ => (D.koop v m).toContinuousLinearMap)
    (fun _ x => (D.koop v m).norm_map x) x

end RieszBases.Suspension.Data
