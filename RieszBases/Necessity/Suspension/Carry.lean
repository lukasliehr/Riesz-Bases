module

public import RieszBases.Necessity.Suspension.Mode

@[expose] public section

/-!
# The integer translation across the boundary of the square

We use the centered fundamental domain, with the upper endpoint included.
The cocycle is determined by the two centered lifts and the shift vector.
-/

open MeasureTheory Set Filter Topology UnitAddTorus
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal

noncomputable section

namespace RieszBases.Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)
local notation "T^" n => UnitAddTorus (Fin n)

variable {n : ℕ}

theorem intVec_tProj {x y : E^2} (h : tProj x = tProj y) :
    ∃ k : Index, intVec k = y - x := by
  have he : ∀ i, ∃ k : ℤ, (k : ℝ) = y i - x i := by
    intro i
    have hc : (x i : UnitAddCircle) = (y i : UnitAddCircle) := congrFun h i
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hc)
    rw [zsmul_eq_mul, mul_one] at hk
    exact ⟨k,by rw [hk]; ring⟩
  choose k hk using he
  exact ⟨k, by ext i; exact hk i⟩

/-- Translation on the square, with opposite edges identified. -/
def rot (v : E^2) (s : T^2) := s + tProj v

theorem measurePreserving_rot (v : E^2) : MeasurePreserving (rot v) :=
  measurePreserving_add_right volume _

theorem carry_exists (v : E^2) (s : T^2) :
    ∃ k : Index, intVec k = tLift 2 s + v - tLift 2 (rot v s) := by
  apply intVec_tProj
  rw [tProj_tLift, tProj_add, tProj_tLift]
  rfl

def carry (v : E^2) (s : T^2) : Index := (carry_exists v s).choose

theorem intVec_carry (v : E^2) (s : T^2) :
    intVec (carry v s) = tLift 2 s + v - tLift 2 (rot v s) :=
  (carry_exists v s).choose_spec

theorem measurable_carry (v : E^2) : Measurable (carry v) := by
  refine measurable_to_countable' fun k => ?_
  have h : {s | carry v s = k} =
      {s | tLift 2 s + v - tLift 2 (rot v s) = intVec k} := by
    ext s
    simp only [mem_ofPred, ← intVec_carry, intVec_injective.eq_iff]
  change MeasurableSet {s | carry v s = k}
  rw [h]
  exact measurableSet_eq_fun
    ((measurableEmbedding_tLift.measurable.add_const v).sub
      (measurableEmbedding_tLift.measurable.comp (measurePreserving_rot v).measurable))
    measurable_const

theorem rot_zero (s : T^2) : rot 0 s = s := by
  have h : tProj (0 : E^2) = 0 := by rw [← tLift_zero, tProj_tLift]
  rw [rot, h, add_zero]

theorem rot_add (v w : E^2) (s : T^2) : rot (v+w) s = rot w (rot v s) := by
  simp only [rot, tProj_add, add_assoc]

theorem carry_zero (s : T^2) : carry 0 s = 0 := by
  apply intVec_injective
  rw [intVec_carry, rot_zero, add_zero, sub_self]
  ext i
  simp [intVec]

theorem intVec_add (k l : Index) : intVec (k+l) = intVec k + intVec l := by
  ext i
  simp [intVec]

theorem carry_add (v w : E^2) (s : T^2) :
    carry (v+w) s = carry v s + carry w (rot v s) := by
  apply intVec_injective
  rw [intVec_add, intVec_carry, intVec_carry, intVec_carry, rot_add]
  abel

theorem carry_of_mem {v : E^2} {s : T^2} (h : tLift 2 s + v ∈ cCube 2) :
    carry v s = 0 := by
  have he : tProj (tLift 2 s + v) = rot v s := by rw [tProj_add, tProj_tLift]; rfl
  apply intVec_injective
  rw [intVec_carry, ← he, tLift_tProj h, sub_self]
  ext i
  simp [intVec]

def pair (k : Index) (m : Fin n → ℤ) : Fin (n+2) → ℤ := Fin.cons (k 0) (Fin.cons (k 1) m)

theorem pair_zero : pair 0 (0 : Fin n → ℤ) = 0 := by
  funext i
  refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => rfl) j) i

theorem pair_add (k l : Index) (m p : Fin n → ℤ) :
    pair (k+l) (m+p) = pair k m + pair l p := by
  funext i
  refine Fin.cases rfl (fun j => Fin.cases rfl (fun t => rfl) j) i

theorem pair_split (k : Index) (m : Fin n → ℤ) :
    pair k m = pair k 0 + pair 0 m := by rw [← pair_add, add_zero, zero_add]

theorem mFourier_pair (k : Index) (m : Fin n → ℤ) (θ : T^(n+2)) :
    mFourier (pair k m) θ =
      e (intVec k) (front θ) * mFourier m (Fin.tail (Fin.tail θ)) := by
  rw [front, e_intVec_tLift, pair]
  simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, Fin.prod_univ_zero, mul_one, Fin.tail]
  rw [mul_assoc]
  rfl

theorem mFourier_tProj (k : Index) (v : E^2) :
    mFourier k (tProj v) = e (intVec k) v := by
  simp only [mFourier, ContinuousMap.coe_mk, tProj, fourier_coe_apply, e, PiLp.inner_apply,
    ← Complex.exp_sum, intVec]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
  (R : UnitaryRepZd (n+2) H)

theorem phase_intVec (k : Index) (x : H) :
    phase R (intVec k) x = R.S (pair k 0) x := by
  apply R.modelV.injective
  refine lp.ext (funext fun j => Lp.ext ?_)
  rw [R.modelV_S, charOp]
  filter_upwards [modelV_phase R (intVec k) x j, coeFn_mulL2 _ _ _ _ _ (R.modelV x j)]
    with θ h₁ h₂
  rw [h₁, h₂, mFourier_pair, mFourier_zero, ContinuousMap.one_apply, mul_one]

theorem S_phase (p : Fin (n+2) → ℤ) (v : E^2) (x : H) :
    R.S p (phase R v x) = phase R v (R.S p x) := by
  apply R.modelV.injective
  refine lp.ext (funext fun j => Lp.ext ?_)
  have hS : ∀ y, R.modelV (R.S p y) j =ᵐ[R.modelMeasure j]
      fun θ => mFourier p θ * R.modelV y j θ := by
    intro y
    rw [R.modelV_S, charOp]
    exact coeFn_mulL2 _ _ _ _ _ _
  filter_upwards [modelV_phase R v x j, modelV_phase R v (R.S p x) j, hS x, hS (phase R v x)]
    with θ h₁ h₂ h₃ h₄
  rw [h₄, h₁, h₂, h₃, mul_left_comm]

theorem shift_mode (v : E^2) (m : Fin n → ℤ) (k : Index) (x : H) (s : T^2) :
    R.S (pair (carry v s) m) (mFourier k (rot v s) • phase R (tLift 2 (rot v s)) x) =
      mFourier k s • phase R (tLift 2 s)
        (e (intVec k) v • phase R v (R.S (pair 0 m) x)) := by
  rw [pair_split, map_smul, R.S_apply_add, S_phase, ← phase_intVec, ← phase_add,
    intVec_carry, sub_add_cancel, phase_add, rot, mFourier_add_apply, mFourier_tProj,
    map_smul, mul_smul]

end RieszBases.Suspension
