module

public import RieszBases.Necessity.Suspension.Elementary
public import RieszBases.Necessity.Suspension.Intertwine
public import RieszBases.Necessity.Suspension.Average

@[expose] public section

/-!
# Null sets and tail projection norms

The tail in the joint spectrum is represented in the centered cube. A
set with null tail sections gives the zero projection. On vectors with
one sequence coordinate a pure tail projection takes the corresponding
fraction of the squared norm.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

noncomputable section

namespace RieszBases.Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)
local notation "T^" n => UnitAddTorus (Fin n)

variable {n : ℕ}

def tails (x : E^(n+2)) : E^n := tailE (tailE x)

theorem measurable_tails : Measurable (tails (n := n)) :=
  continuous_tailE.measurable.comp continuous_tailE.measurable

def tailSet (B : Set (E^n)) : Set (E^(n+2)) := tails ⁻¹' B

theorem freq_joinT (k : Index) (s : T^2) (t : T^n) :
    freq k (joinT (s,t)) = consE (tLift 2 s 0 + k 0)
      (consE (tLift 2 s 1 + k 1) (tLift n t)) := by
  refine ext_consE rfl (ext_consE rfl ?_)
  rw [freq_tail,tailE_consE,tailE_consE]
  rfl

theorem tails_freq (k : Index) (θ : T^(n+2)) :
    tails (freq k θ) = tLift n (Fin.tail (Fin.tail θ)) := freq_tail k θ

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
  (R : UnitaryRepZd (n+2) H)

theorem spec_mode (B : Set (E^(n+2))) (k : Index) (x : H) :
    spec R B (mode R k x) = mode R k (R.spec (freq k ⁻¹' B) x) := by
  apply (model R).injective
  refine lp.ext (funext ?_)
  rintro ⟨j,l⟩
  rw [model_spec]
  by_cases h : k = l
  · subst l
    rw [model_mode,model_mode,R.modelV_spec,R.specL_apply]
  · rw [model_mode_ne R _ h, model_mode_ne R _ h, map_zero]

theorem spec_tailSet {B : Set (E^n)} (hB : MeasurableSet B) :
    spec R (tailSet B) = onValues (R.spec {θ | tLift n (Fin.tail (Fin.tail θ)) ∈ B}) := by
  let C := {θ : T^(n+2) | tLift n (Fin.tail (Fin.tail θ)) ∈ B}
  have hm : Measurable (fun θ : T^(n+2) => Fin.tail (Fin.tail θ)) :=
    Measurable.of_eval fun i => measurable_pi_apply i.succ.succ
  have hC : MeasurableSet C := (measurableEmbedding_tLift.measurable.comp hm) hB
  refine eq_on_modes R fun k x => ?_
  have he : freq k ⁻¹' tailSet B = C := by
    ext θ
    exact (congrArg (fun z => z ∈ B) (tails_freq k θ)).to_iff
  rw [spec_mode,he]
  refine Lp.ext ?_
  filter_upwards [coeFn_mode R k (R.spec C x), coeFn_mode R k x,
    coeFn_onValues (R.spec C) (mode R k x)] with s h₁ h₂ h₃
  change mode R k (R.spec C x) s = onValues (R.spec C) (mode R k x) s
  rw [h₁,h₃,h₂,map_smul,phase_spec R _ hC]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem norm_sq_space (x : Space H) : ‖x‖ ^ 2 = ∫ s, ‖x s‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  have h : ∀ s, ⟪x s,x s⟫_ℂ = ((‖x s‖ ^ 2 : ℝ) : ℂ) := fun s => by
    rw [inner_self_eq_norm_sq_to_K]; simp
  simp_rw [h]
  rw [integral_complex_ofReal]
  simp

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem norm_sq_onValues (A : H →L[ℂ] H) (x : Space H) {c : ℝ}
    (h : ∀ᵐ s ∂volume, ‖A (x s)‖ ^ 2 = c * ‖x s‖ ^ 2) :
    ‖onValues A x‖ ^ 2 = c * ‖x‖ ^ 2 := by
  rw [norm_sq_space (onValues A x),norm_sq_space x,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h,coeFn_onValues A x] with s h₁ h₂
  rw [h₂,h₁]

end

namespace Data

variable (D : Data n)

theorem spec_null {B : Set (E^(n+2))} (hB : MeasurableSet B)
    (hnull : ∀ a r : ℝ, volume {y | consE a (consE r y) ∈ B} = 0) : spec D.R B = 0 := by
  refine eq_on_modes D.R fun k x => ?_
  have hz : D.R.spec (freq k ⁻¹' B) = 0 := by
    refine D.lattice_null (measurable_freq k hB) fun s => ?_
    let F := {y | consE (tLift 2 s 0 + k 0) (consE (tLift 2 s 1 + k 1) y) ∈ B}
    have hm : MeasurableSet F := by
      exact (measurable_consE.comp (measurable_const.prodMk
        (measurable_consE.comp (measurable_const.prodMk measurable_id)))) hB
    have he : {t : T^n | joinT (s,t) ∈ freq k ⁻¹' B} = tLift n ⁻¹' F := by
      ext t
      simp only [mem_ofPred,mem_preimage,freq_joinT,F]
    rw [he,measurePreserving_tLift.measure_preimage hm.nullMeasurableSet,Measure.restrict_apply hm]
    exact measure_mono_null inter_subset_left (hnull _ _)
  have hh : D.R.spec (freq k ⁻¹' B) x = 0 := congrArg (fun A : D.H →L[ℂ] D.H => A x) hz
  exact (spec_mode D.R B k x).trans ((congrArg (mode D.R k) hh).trans (map_zero _))

theorem ae_single_of_U {x : D.G} {i : Tail n} {f : Lp ℂ 2 D.μ}
    (h : D.U x = lp.single 2 i f) :
    ∀ᵐ s ∂volume, x s = lp.single 2 i (x s i) := by
  have hz : ∀ j : Tail n, j ≠ i → ∀ᵐ s ∂volume, x s j = 0 := by
    intro j hji
    have hx := D.coeFn_U x j
    rw [h, lp.single_apply, Pi.single_eq_of_ne hji] at hx
    filter_upwards [hx, Measure.ae_ae_of_ae_prod (Lp.coeFn_zero ℂ 2 D.μ)] with s hs h₀
    refine Lp.ext ?_
    filter_upwards [hs,h₀,Lp.coeFn_zero ℂ 2 D.ν] with y h₁ h₂ h₃
    exact h₁.symm.trans (h₂.trans h₃.symm)
  have he : ∀ᵐ s ∂volume, ∀ j : Tail n, j ≠ i → x s j = 0 :=
    ae_all_iff.2 fun j => by
      by_cases hji : j = i
      · exact ae_of_all _ fun _ h' => (h' hji).elim
      filter_upwards [hz j hji] with s hs _
      exact hs
  filter_upwards [he] with s hs
  refine lp.ext (funext fun j => ?_)
  rw [lp.single_apply]
  by_cases hji : j = i
  · subst j; rw [Pi.single_eq_same]
  rw [Pi.single_eq_of_ne hji,hs j hji]

private theorem norm_tail_entry {B : Set (E^n)} (hB : MeasurableSet B)
    (i : Tail n) (y : D.H) (hy : y = lp.single 2 i (y i)) :
    ‖D.R.spec {θ | tLift n (Fin.tail (Fin.tail θ)) ∈ B} y‖ ^ 2 =
      volume.real (tLift n ⁻¹' B) * ‖y‖ ^ 2 := by
  rw [hy,lp.norm_single (by norm_num)]
  exact D.norm_spec_single_tail (measurableEmbedding_tLift.measurable hB) i (y i)

theorem norm_tail_of_single {x : D.G} {i : Tail n} {f : Lp ℂ 2 D.μ}
    (h : D.U x = lp.single 2 i f) {B : Set (E^n)} (hB : MeasurableSet B) :
    ‖spec D.R (tailSet B) x‖ ^ 2 = volume.real (tLift n ⁻¹' B) * ‖x‖ ^ 2 := by
  let C := tLift n ⁻¹' B
  let A := D.R.spec {θ | Fin.tail (Fin.tail θ) ∈ C}
  refine (congrArg (fun T : D.G →L[ℂ] D.G => ‖T x‖ ^ 2) (spec_tailSet D.R hB)).trans ?_
  exact norm_sq_onValues A x ((D.ae_single_of_U h).mono fun s hs =>
    D.norm_tail_entry hB i (x s) hs)

theorem norm_tail_of_single_cube {x : D.G} {i : Tail n} {f : Lp ℂ 2 D.μ}
    (h : D.U x = lp.single 2 i f) {B : Set (E^n)} (hB : MeasurableSet B) (hc : B ⊆ cCube n) :
    ‖spec D.R (tailSet B) x‖ ^ 2 = volume.real B * ‖f‖ ^ 2 := by
  have hn : ‖x‖ = ‖f‖ := by rw [← D.U.norm_map x, h, lp.norm_single (by norm_num)]
  rw [D.norm_tail_of_single h hB, hn, measureReal_def, measureReal_def,
    measurePreserving_tLift.measure_preimage hB.nullMeasurableSet, Measure.restrict_apply hB,
    inter_eq_left.mpr hc]

end Data

end RieszBases.Suspension
