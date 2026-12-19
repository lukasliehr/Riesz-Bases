module

public import RieszBases.Necessity.Suspension.Model

@[expose] public section

/-!
# Joint spectral coordinates and projections

The mode of index `k` adds the integer vector `k` to the leading coordinates
and keeps the centered lifts of the remaining torus coordinates. Projection
onto a Borel set in these variables acts componentwise.
-/

open MeasureTheory Set Filter Topology UnitAddTorus ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal

noncomputable section

namespace RieszBases.Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)
local notation "T^" n => UnitAddTorus (Fin n)

section Diagonal

variable {ι : Type*} {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
  [∀ i, InnerProductSpace ℂ (F i)]

/-- Direct sum of a family of contractions. -/
def diagonal (A : ∀ i, F i →L[ℂ] F i) (hA : ∀ i x, ‖A i x‖ ≤ ‖x‖) :
    lp F 2 →L[ℂ] lp F 2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun i => A i (x i),
        memℓp_gen' (C := ‖x‖ ^ (2 : ℝ≥0∞).toReal) fun s =>
          (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (norm_nonneg _) (hA i _)
            (by norm_num)).trans (lp.sum_rpow_le_norm_rpow (by norm_num) x s)⟩
      map_add' := fun x y => lp.ext (funext fun i => map_add (A i) (x i) (y i))
      map_smul' := fun c x => lp.ext (funext fun i => map_smul (A i) c (x i)) }
    1 fun x => by
      rw [one_mul]
      exact lp.norm_mono (by norm_num) (fun i => hA i (x i))

theorem diagonal_apply (A : ∀ i, F i →L[ℂ] F i) (hA : ∀ i x, ‖A i x‖ ≤ ‖x‖)
    (x : lp F 2) (i : ι) : diagonal A hA x i = A i (x i) := rfl

end Diagonal

variable {n : ℕ}

def shiftVec (n : ℕ) (k : Index) : E^(n+2) :=
  consE (k 0) (consE (k 1) 0)

def freq (k : Index) (θ : T^(n+2)) : E^(n+2) :=
  tLift (n+2) θ + shiftVec n k

theorem measurable_freq (k : Index) : Measurable (freq (n := n) k) :=
  measurableEmbedding_tLift.measurable.add_const _

@[simp] theorem freq_zero : freq (n := n) 0 = tLift (n+2) := by
  have h : shiftVec n 0 = 0 := by
    refine ext_consE ?_ (ext_consE ?_ ?_)
    · simp [shiftVec]
    · simp [shiftVec]
    · rfl
  funext θ
  rw [freq, h, add_zero]

theorem freq_zero_coord (k : Index) (θ : T^(n+2)) :
    freq k θ 0 = front θ 0 + k 0 := rfl

theorem freq_one_coord (k : Index) (θ : T^(n+2)) :
    freq k θ (Fin.succ 0) = front θ 1 + k 1 := rfl

theorem freq_tail (k : Index) (θ : T^(n+2)) :
    tailE (tailE (freq k θ)) = tailE (tailE (tLift (n+2) θ)) := by
  rw [freq, tailE_add, tailE_add, shiftVec, tailE_consE, tailE_consE, add_zero]

def Small (B : Set (E^(n+2))) : Prop :=
  ∀ x ∈ B, |x 0| < 1 / 2 ∧ |x (Fin.succ 0)| < 1 / 2

theorem mode_zero_of_small {B : Set (E^(n+2))} (hB : Small B)
    {k : Index} {θ : T^(n+2)} (h : freq k θ ∈ B) : k = 0 := by
  have hu : ∀ i, |front θ i + k i| < 1 / 2 := by
    intro i
    fin_cases i
    · exact (hB _ h).1
    · exact (hB _ h).2
  funext i
  have ha := abs_le.mp (abs_front_le θ i)
  have hb := abs_lt.mp (hu i)
  have hc : (-1 : ℤ) < k i ∧ k i < 1 := by
    constructor
    · exact_mod_cast (show (-1 : ℝ) < k i by linarith)
    · exact_mod_cast (show (k i : ℝ) < 1 by linarith)
  change k i = 0
  omega

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
  (R : UnitaryRepZd (n + 2) H)

/-- Indicator multipliers in the joint spectral coordinates. -/
def spec (B : Set (E^(n+2))) : Space H →L[ℂ] Space H :=
  (model R).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    diagonal (F := Component R) (fun i => indL2 (R.modelMeasure i.1) (freq i.2 ⁻¹' B))
      (fun _ x => norm_indL2_le _ x) ∘L (model R).toContinuousLinearEquiv.toContinuousLinearMap

theorem model_spec (B : Set (E^(n+2))) (x : Space H) (i : Block) :
    model R (spec R B x) i = indL2 (R.modelMeasure i.1) (freq i.2 ⁻¹' B) (model R x i) := by
  change model R ((model R).symm _) i = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem coeFn_model_spec {B : Set (E^(n+2))} (hB : MeasurableSet B) (x : Space H) (i : Block) :
    model R (spec R B x) i =ᵐ[R.modelMeasure i.1]
      fun θ => (freq i.2 ⁻¹' B).indicator 1 θ * model R x i θ := by
  rw [model_spec]
  exact coeFn_indL2 (measurable_freq _ hB) _

theorem isStarProjection_spec {B : Set (E^(n+2))} (hB : MeasurableSet B) :
    IsStarProjection (spec R B) where
  isIdempotentElem := by
    refine ContinuousLinearMap.ext fun x => ?_
    change spec R B (spec R B x) = spec R B x
    apply (model R).injective
    refine lp.ext (funext fun i => ?_)
    rw [model_spec, model_spec,
      indL2_indL2 (measurable_freq i.2 hB) (measurable_freq i.2 hB), inter_self]
  isSelfAdjoint := by
    refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun x y => ?_
    change ⟪spec R B x,y⟫_ℂ = ⟪x,spec R B y⟫_ℂ
    rw [← (model R).inner_map_map (spec R B x), ← (model R).inner_map_map x,
      lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun i => ?_
    rw [model_spec, model_spec, inner_indL2_left (measurable_freq i.2 hB)]

theorem spec_mul_spec {B C : Set (E^(n+2))} (hB : MeasurableSet B) (hC : MeasurableSet C) :
    spec R B * spec R C = spec R (B ∩ C) := by
  refine ContinuousLinearMap.ext fun x => ?_
  change spec R B (spec R C x) = spec R (B ∩ C) x
  apply (model R).injective
  refine lp.ext (funext fun i => ?_)
  rw [model_spec, model_spec, model_spec]
  exact indL2_indL2 (measurable_freq i.2 hB) (measurable_freq i.2 hC) _

theorem spec_small {B : Set (E^(n+2))} (hB : Small B) :
    spec R B = lift (mode R 0) (R.spec (tLift (n+2) ⁻¹' B)) := by
  refine ContinuousLinearMap.ext fun x => (model R).injective (lp.ext (funext ?_))
  rintro ⟨j,k⟩
  rw [model_spec, lift_apply]
  by_cases hk : k = 0
  · subst k
    rw [model_mode, R.modelV_spec, R.specL_apply, model_apply]
    simp only [freq_zero]
  · have he : freq k ⁻¹' B = ∅ :=
      eq_empty_of_forall_notMem fun _ ht => hk (mode_zero_of_small hB ht)
    rw [model_mode_ne R _ (Ne.symm hk), show (j,k).2 = k from rfl, he, indL2_empty]
    rfl

end RieszBases.Suspension
