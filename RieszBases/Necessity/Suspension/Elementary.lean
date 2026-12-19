module

public import RieszBases.Necessity.Suspension.Action
public import RieszBases.Necessity.Suspension.Joint

@[expose] public section

/-!
# Product law and null slices for the two-direction suspension

Before suspension the measure of an elementary vector is the product of
its two-coordinate spectral measure and Haar measure in the tail. This
also kills null slices on every suspended mode.
-/

open MeasureTheory Set Filter Topology UnitAddTorus
open scoped InnerProductSpace ENNReal NNReal

noncomputable section

namespace RieszBases.Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)
local notation "T^" n => UnitAddTorus (Fin n)

variable {n : ℕ}

def joinT (p : (T^2) × (T^n)) : T^(n+2) :=
  Fin.cons (p.1 0) (Fin.cons (p.1 1) p.2)

def plane (θ : T^(n+2)) : T^2 := ![θ 0, θ (Fin.succ 0)]

theorem measurable_joinT : Measurable (joinT (n := n)) := by
  refine Measurable.of_eval fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · change Measurable (fun p : (T^2) × (T^n) => p.1 0)
    exact (measurable_pi_apply 0).comp measurable_fst
  refine Fin.cases ?_ (fun k => ?_) j
  · change Measurable (fun p : (T^2) × (T^n) => p.1 1)
    exact (measurable_pi_apply 1).comp measurable_fst
  exact (measurable_pi_apply k).comp measurable_snd

theorem measurable_plane : Measurable (plane (n := n)) := by
  refine Measurable.of_eval fun i => ?_
  fin_cases i
  · exact measurable_pi_apply 0
  · exact measurable_pi_apply (Fin.succ 0)

theorem plane_joinT (p : (T^2) × (T^n)) : plane (joinT p) = p.1 := by
  funext i
  fin_cases i <;> rfl

theorem tail_joinT (p : (T^2) × (T^n)) : Fin.tail (Fin.tail (joinT p)) = p.2 := rfl

theorem mFourier_joinT (k : Index) (m : Fin n → ℤ) (p : (T^2) × (T^n)) :
    mFourier (pair k m) (joinT p) = mFourier k p.1 * mFourier m p.2 := by
  rw [mFourier_pair, tail_joinT]
  change e (intVec k) (tLift 2 (plane (joinT p))) * _ = _
  rw [plane_joinT,e_intVec_tLift]

theorem exists_pair (a : Fin (n+2) → ℤ) : ∃ k m, a = pair k (m : Fin n → ℤ) := by
  refine ⟨![a 0,a (Fin.succ 0)], Fin.tail (Fin.tail a),?_⟩
  funext i
  refine Fin.cases rfl (fun j => Fin.cases rfl (fun l => rfl) j) i

def box (n : ℕ) (ρ : Measure (T^2)) : Measure (T^(n+2)) :=
  (ρ.prod (volume : Measure (T^n))).map joinT

instance (ρ : Measure (T^2)) [IsFiniteMeasure ρ] : IsFiniteMeasure (box n ρ) := by
  unfold box; infer_instance

theorem box_apply (ρ : Measure (T^2)) [IsFiniteMeasure ρ]
    {B : Set (T^(n+2))} (hB : MeasurableSet B) :
    box n ρ B = ∫⁻ s, volume {t | joinT (s,t) ∈ B} ∂ρ := by
  rw [box, Measure.map_apply measurable_joinT hB, Measure.prod_apply (measurable_joinT hB)]
  rfl

theorem integral_box (ρ : Measure (T^2)) [IsFiniteMeasure ρ] (k : Index) (m : Fin n → ℤ) :
    ∫ θ, mFourier (pair k m) θ ∂box n ρ =
      (∫ s, mFourier k s ∂ρ) * (if m = 0 then 1 else 0) := by
  rw [box, integral_map measurable_joinT.aemeasurable (mFourier _).continuous.aestronglyMeasurable]
  simp_rw [mFourier_joinT]
  rw [integral_prod_mul (fun s => mFourier k s) (fun t => mFourier m t),integral_mFourier]

namespace Data

variable (D : Data n)

def planeMeasure (f : Lp ℂ 2 D.ν) : Measure (T^2) :=
  ((koopman D.ν D.inv).spMeasure f).map plane

instance (f : Lp ℂ 2 D.ν) : IsFiniteMeasure (D.planeMeasure f) := by
  unfold planeMeasure; infer_instance

theorem planeMeasure_univ (f : Lp ℂ 2 D.ν) :
    D.planeMeasure f univ = ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [planeMeasure, Measure.map_apply measurable_plane .univ, preimage_univ,
    UnitaryRepZd.spMeasure_univ]

theorem integral_planeMeasure (f : Lp ℂ 2 D.ν) (k : Index) :
    ∫ s, mFourier k s ∂D.planeMeasure f = ⟪f,koopOp D.ν D.inv (pair k 0) f⟫_ℂ := by
  rw [planeMeasure, integral_map measurable_plane.aemeasurable
    (mFourier _).continuous.aestronglyMeasurable, ← koopman_S, UnitaryRepZd.inner_S_self]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  rw [mFourier_pair, mFourier_zero, ContinuousMap.one_apply, mul_one]
  exact (e_intVec_tLift k (plane θ)).symm

theorem S_single (k : Index) (m i : Tail n) (f : Lp ℂ 2 D.ν) :
    D.R.S (pair k m) (lp.single 2 i f) = lp.single 2 (i+m) (koopOp D.ν D.inv (pair k m) f) :=
  HullTwist.shift_single D.ν D.inv HullTwist.ridgeIndex (pair k m) i f

theorem spMeasure_single (i : Tail n) (f : Lp ℂ 2 D.ν) :
    D.R.spMeasure (lp.single 2 i f) = box n (D.planeMeasure f) := by
  refine D.R.spMeasure_eq_of_fourier _ fun a => ?_
  obtain ⟨k,m,rfl⟩ := exists_pair a
  rw [integral_box, D.integral_planeMeasure, D.S_single, inner_single_single]
  by_cases h : m = 0
  · simp [h]
  · have hi : i ≠ i+m := fun h' => h (by simpa using h')
    simp [h,hi]

theorem norm_spec_single_sq {B : Set (T^(n+2))} (hB : MeasurableSet B)
    (i : Tail n) (f : Lp ℂ 2 D.ν) :
    ‖D.R.spec B (lp.single 2 i f)‖ ^ 2 =
      (∫⁻ s, volume {t | joinT (s,t) ∈ B} ∂D.planeMeasure f).toReal := by
  rw [D.R.norm_spec_sq hB, D.spMeasure_single, measureReal_def, box_apply _ hB]

theorem lattice_null {B : Set (T^(n+2))} (hB : MeasurableSet B)
    (hnull : ∀ s, volume {t | joinT (s,t) ∈ B} = 0) : D.R.spec B = 0 := by
  have hz : ∀ (i : Tail n) (f : Lp ℂ 2 D.ν), D.R.spec B (lp.single 2 i f) = 0 := by
    intro i f
    have h := D.norm_spec_single_sq hB i f
    simp only [hnull,lintegral_zero, ENNReal.toReal_zero] at h
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h)
  refine ContinuousLinearMap.ext fun x => ?_
  have h := (lp.hasSum_single (p := 2) (by norm_num) x).map (D.R.spec B) (D.R.spec B).continuous
  have he : D.R.spec B ∘ (fun i => lp.single 2 i (x i)) = fun _ => 0 :=
    funext fun i => hz i (x i)
  rw [he] at h
  exact h.unique hasSum_zero

theorem norm_spec_single_tail {B : Set (T^n)} (hB : MeasurableSet B)
    (i : Tail n) (f : Lp ℂ 2 D.ν) :
    ‖D.R.spec {θ | Fin.tail (Fin.tail θ) ∈ B} (lp.single 2 i f)‖ ^ 2 =
      volume.real B * ‖f‖ ^ 2 := by
  have hm : Measurable (fun θ : T^(n+2) => Fin.tail (Fin.tail θ)) :=
    Measurable.of_eval fun i => measurable_pi_apply i.succ.succ
  refine (D.norm_spec_single_sq (hm hB) i f).trans ?_
  change (∫⁻ _s, volume B ∂D.planeMeasure f).toReal = _
  rw [lintegral_const, D.planeMeasure_univ, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
  rfl

end Data

end RieszBases.Suspension
