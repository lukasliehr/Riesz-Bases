module

public import RieszBases.Necessity.Suspension.Commute

@[expose] public section

/-!
# Real tail phases from the integer tail action
-/

open MeasureTheory Set Filter Topology UnitAddTorus ContinuousLinearMap
open scoped InnerProductSpace ENNReal

noncomputable section

namespace RieszBases.Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)
local notation "T^" n => UnitAddTorus (Fin n)

variable {n : ℕ}

private theorem tail_map_meas : Measurable (fun z : E^(n+2) => tProj (tails z)) := by
  refine Measurable.of_eval fun i => ?_
  exact (AddCircle.continuous_mk' (1:ℝ)).measurable.comp
    ((PiLp.continuous_apply 2 _ i).measurable.comp measurable_tails)

theorem e_tail {w : E^(n+2)} (hw : lead w = 0) (z : E^(n+2)) :
    e w z = e (tails w) (tails z) := by
  have ha : w 0 = 0 := congrArg (fun x : E^2 => x 0) hw
  have hb : w (Fin.succ 0) = 0 := congrArg (fun x : E^2 => x 1) hw
  have he (x : E^(n+2)) : x = consE (x 0) (consE (x (Fin.succ 0)) (tails x)) :=
    ((congrArg (consE (x 0)) (consE_tailE (tailE x))).trans (consE_tailE x)).symm
  conv_lhs => rw [e_eq_exp_ofReal_mul_I,he w,he z,inner_consE,inner_consE,ha,hb,
    zero_mul,zero_mul,zero_add,zero_add]
  exact (e_eq_exp_ofReal_mul_I _ _).symm

private theorem integral_of_tail {μ : Measure (E^(n+2))}
    (hμ : ∀ᵐ z ∂μ, tails z ∈ cCube n) {w : E^(n+2)} (hw : lead w = 0) :
    ∫ z, e w z ∂μ = ∫ θ, e (tails w) (tLift n θ)
      ∂μ.map (fun z => tProj (tails z)) := by
  have hm : Measurable (fun θ : T^n => e (tails w) (tLift n θ)) :=
    (measurable_e _).comp measurableEmbedding_tLift.measurable
  rw [integral_map tail_map_meas.aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [hμ] with z hz
  rw [tLift_tProj hz,e_tail hw]

private theorem tail_unique {μ ν : Measure (E^(n+2))} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ z ∂μ, tails z ∈ cCube n) (hν : ∀ᵐ z ∂ν, tails z ∈ cCube n)
    (h : ∀ m : Fin n → ℤ, ∫ z, e (pack 0 m) z ∂μ = ∫ z, e (pack 0 m) z ∂ν)
    {w : E^(n+2)} (hw : lead w = 0) : ∫ z, e w z ∂μ = ∫ z, e w z ∂ν := by
  have hp (m : Fin n → ℤ) : lead (pack 0 m) = 0 := by
    ext i
    fin_cases i <;> rfl
  have he : μ.map (fun z => tProj (tails z)) = ν.map (fun z => tProj (tails z)) := by
    refine measure_eq_of_fourier_eq fun m => ?_
    have ht := h m
    rw [integral_of_tail hμ (hp m), integral_of_tail hν (hp m)] at ht
    have hm : tails (pack 0 m) = intVec m := rfl
    simp only [hm, e_intVec_tLift] at ht
    exact ht
  rw [integral_of_tail hμ hw,integral_of_tail hν hw,he]

namespace Data

variable (D : Data n) {A : D.W →L[ℂ] D.W}

theorem commute_tail_flow (h : ∀ m, Commute A (D.twist 0 m))
    {w : E^(n+2)} (hw : lead w = 0) (s : ℝ) :
    Commute A ((D.scalar w).flow s) := by
  have hw' : lead (s • w) = 0 := by
    have he : lead (s • w) = s • lead w := by ext i; fin_cases i <;> rfl
    rw [he,hw,smul_zero]
  have h' (m : Tail n) : Commute (adjoint A) (D.twist 0 m) := by
    have ha := congrArg star (h (-m)).eq
    simp only [star_mul,ContinuousLinearMap.star_eq_adjoint,D.adjoint_twist,neg_zero,neg_neg] at ha
    exact ha.symm
  refine commutes_of_polarized A _ fun x y => ?_
  have hi (z r : D.W) := D.density_add z r ((D.scalar w).flow s) (measurable_e (s • w))
    (fun _ => (norm_e _ _).le) (fun u => D.inner_scalar_flow_eq u w s)
  have hs (z r : D.W) : ∀ᵐ t ∂(D.density z + D.density r), tails t ∈ cCube n :=
    ae_add_measure_iff.mpr ⟨D.density_tail z,D.density_tail r⟩
  refine (hi _ _).trans ((tail_unique (hs _ _) (hs _ _) ?_ hw').trans (hi _ _).symm)
  intro m
  have ht (z r : D.W) := D.density_add z r (D.twist 0 m) (measurable_e (pack 0 m))
    (fun _ => (norm_e _ _).le) (fun u => D.inner_twist_eq u 0 m)
  exact (ht _ _).symm.trans ((polarized_of_commutes A _ (h m) (h' m) x y).trans (ht _ _))

end Data

end RieszBases.Suspension
