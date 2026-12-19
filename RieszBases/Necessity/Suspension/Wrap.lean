module

public import RieszBases.Necessity.Suspension.Action

@[expose] public section

/-!
# Resolving torus translations into suspension shifts

The integer part of a displacement between two centered unit squares
belongs to the fixed finite set introduced below. Subtracting it gives
the shift that acts without displacing the hull.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

noncomputable section

namespace RieszBases.Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)
local notation "T^" n => UnitAddTorus (Fin n)

def offsets : Finset Index := Fintype.piFinset (fun _ => Finset.Icc (-1 : ℤ) 1)

theorem carry_mem_offsets (s t : T^2) : carry (tLift 2 t) s ∈ offsets := by
  rw [offsets, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hc : (carry (tLift 2 t) s i : ℝ) =
      tLift 2 s i + tLift 2 t i - tLift 2 (rot (tLift 2 t) s) i :=
    congrArg (fun x : E^2 => x i) (intVec_carry (tLift 2 t) s)
  have h₁ := abs_le.mp (abs_tLift_le s i)
  have h₂ := abs_le.mp (abs_tLift_le t i)
  have h₃ := abs_le.mp (abs_tLift_le (rot (tLift 2 t) s) i)
  have hl : (-2 : ℤ) < carry (tLift 2 t) s i := by
    exact_mod_cast (show (-2 : ℝ) < carry (tLift 2 t) s i by linarith)
  have hu : carry (tLift 2 t) s i < (2 : ℤ) := by
    exact_mod_cast (show (carry (tLift 2 t) s i : ℝ) < 2 by linarith)
  omega

def step (t : T^2) (k : Index) : E^2 := tLift 2 t - intVec k

theorem add_step (s t : T^2) :
    tLift 2 s + step t (carry (tLift 2 t) s) = tLift 2 (s+t) := by
  rw [step, intVec_carry, rot, tProj_tLift]
  abel

theorem rot_step (s t : T^2) :
    rot (step t (carry (tLift 2 t) s)) s = s+t := by
  have he := congrArg tProj (add_step s t)
  rw [tProj_add,tProj_tLift,tProj_tLift] at he
  exact he

namespace Data

variable {n : ℕ} (D : Data n)

theorem act_step (y : D.Y) (t : T^2) :
    D.act (step t (carry (tLift 2 t) y.1)) 0 y = (y.1+t,y.2) := by
  rw [act_of_mem,rot_step]
  rw [add_step]
  exact tLift_mem_cCube _

def occupied : Set D.Y := Prod.snd ⁻¹' zeroSet D.c D.γ

theorem measurableSet_occupied : MeasurableSet D.occupied := measurable_snd (measurableSet_coord 0)

def patch (t : T^2) (k : Index) : Set D.Y :=
  D.occupied ∩ {y | carry (tLift 2 t) y.1 = k}

theorem measurableSet_patch (t : T^2) (k : Index) : MeasurableSet (D.patch t k) :=
  D.measurableSet_occupied.inter
    (measurableSet_eq_fun ((measurable_carry _).comp measurable_fst) measurable_const)

def mask (t : T^2) (k : Index) : D.W →L[ℂ] D.W :=
  lpTwist (Equiv.refl _) (fun _ => indL2 D.μ (D.patch t k)) (fun _ x => norm_indL2_le _ x)

theorem mask_apply (t : T^2) (k : Index) (x : D.W) (i : Tail n) :
    D.mask t k x i = indL2 D.μ (D.patch t k) (x i) := rfl

def maskedShift (t : T^2) : D.W →L[ℂ] D.W :=
  ∑ k ∈ offsets, D.mask t k * D.twist (step t k) 0

theorem coeFn_maskedShift (t : T^2) (x : D.W) (i : Tail n) :
    (D.maskedShift t x i : D.Y → ℂ) =ᵐ[D.μ]
      fun y => D.occupied.indicator 1 y * x i (y.1+t,y.2) := by
  let f := fun k => D.mask t k (D.twist (step t k) 0 x) i
  have he : D.maskedShift t x i = ∑ k ∈ offsets, f k := by
    rw [maskedShift, sum_apply, lp.coeFn_sum, Finset.sum_apply]
    rfl
  have hp : ∀ᵐ y ∂D.μ, ∀ k, f k y =
      (D.patch t k).indicator 1 y * x i (D.act (step t k) 0 y) := by
    rw [ae_all_iff]
    intro k
    unfold f
    rw [mask_apply,twist_apply,sub_zero]
    filter_upwards [coeFn_indL2 (D.measurableSet_patch t k) (D.koop (step t k) 0 (x i)),
      D.coeFn_koop (step t k) 0 (x i)] with y h₁ h₂
    rw [h₁,h₂]
  rw [he]
  filter_upwards [Lp.coeFn_finsetSum offsets f,hp] with y h₁ h₂
  rw [h₁, Finset.sum_apply]
  rw [Finset.sum_eq_single_of_mem _ (carry_mem_offsets y.1 t)]
  · rw [h₂,act_step]
    by_cases h : y ∈ D.occupied <;> simp [patch,h]
  · intro k _ hne
    have h : y ∉ D.patch t k := fun hy => hne hy.2.symm
    rw [h₂,indicator_of_notMem h, zero_mul]

end Data

end RieszBases.Suspension
