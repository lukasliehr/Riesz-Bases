module

public import RieszBases.Necessity.Suspension.Action

@[expose] public section

/-!
# Maximal patches of simultaneous eigenfunctions

Generalization of the patching argument from `JTrace`. The chosen sequence
belongs to the common eigenspace. Equivariance is then proved separately
for each translation, so the family of translations may be uncountable.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal

noncomputable section

namespace RieszBases.Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {ι : Type*}

section General

variable {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
  [TopologicalSpace.SeparableSpace (Lp ℂ 2 μ)]
  (T : ι → Y → Y) (c : ι → ℂ)

theorem maximal_patch (hc : ∀ i, ‖c i‖ = 1) :
    ∃ g : Y → ℂ, Measurable g ∧ (∀ y, g y = 0 ∨ ‖g y‖ = 1) ∧
      (∀ i, ∀ᵐ y ∂μ, g (T i y) = c i * g y) ∧
      ∀ f : Lp ℂ 2 μ, (∀ i, ∀ᵐ y ∂μ, f (T i y) = c i * f y) →
        ∀ᵐ y ∂μ, g y = 0 → f y = 0 := by
  classical
  let E : Set (Lp ℂ 2 μ) := {f | ∀ i, ∀ᵐ y ∂μ, f (T i y) = c i * f y}
  by_cases hn : E.Nonempty
  · have : Nonempty E := hn.to_subtype
    obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq E
    let F (j : ℕ) := ⇑(u j : Lp ℂ 2 μ)
    have hF : ∀ j, Measurable (F j) := fun j => (Lp.stronglyMeasurable _).measurable
    let p (j : ℕ) (y : Y) := F j y ≠ 0 ∨ ∀ i, F i y = 0
    have hex : ∀ y, ∃ j, p j y := by
      intro y
      by_cases h : ∃ j, F j y ≠ 0
      · exact h.imp fun j hj => Or.inl hj
      · push Not at h
        exact ⟨0,Or.inr h⟩
    have hp : ∀ j, MeasurableSet {y | p j y} := by
      intro j
      have he : {y | p j y} = {y | F j y ≠ 0} ∪ ⋂ i, {y | F i y = 0} := by
        ext y; simp [p]
      rw [he]
      exact ((measurableSet_eq_fun (hF j) measurable_const).compl).union
        (MeasurableSet.iInter fun i => measurableSet_eq_fun (hF i) measurable_const)
    let G (j : ℕ) (y : Y) := F j y / (‖F j y‖ : ℂ)
    have hG : ∀ j, Measurable (G j) := fun j =>
      (hF j).div (Complex.continuous_ofReal.measurable.comp (hF j).norm)
    let g (y : Y) := G (Nat.find (hex y)) y
    have hg : Measurable g := Measurable.find hG hp hex
    have hunit : ∀ j y, F j y ≠ 0 → ‖G j y‖ = 1 := by
      intro j y h
      unfold G
      rw [norm_div,Complex.norm_real,norm_norm,
        div_self (norm_ne_zero_iff.mpr h)]
    have hg0 : ∀ y, g y = 0 → ∀ j, F j y = 0 := by
      intro y hy
      rcases Nat.find_spec (hex y) with h | h
      · have : ‖g y‖ = 1 := hunit _ _ h
        rw [hy,norm_zero] at this
        exact (zero_ne_one this).elim
      exact h
    refine ⟨g,hg,?_,?_,?_⟩
    · intro y
      by_cases h : F (Nat.find (hex y)) y = 0
      · left; simp [g,G,h]
      exact Or.inr (hunit _ _ h)
    · intro i
      have hi : ∀ᵐ y ∂μ, ∀ j, F j (T i y) = c i * F j y := ae_all_iff.2 fun j => (u j).2 i
      have hne : c i ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; norm_num)
      filter_upwards [hi] with y hy
      have hp' : ∀ j, p j (T i y) ↔ p j y := by
        intro j
        simp only [p,hy,mul_eq_zero,hne,false_or,ne_eq]
      have he := find_eq_of_iff (hex (T i y)) (hex y) hp'
      simp only [g,he,G,hy,norm_mul,hc,one_mul]
      ring
    · intro f hf
      let S := {y | g y = 0}
      have hS : MeasurableSet S := measurableSet_eq_fun hg measurable_const
      have hz : ∀ j, indL2 μ S (u j) = 0 := by
        intro j
        refine Lp.ext ?_
        filter_upwards [coeFn_indL2 hS (u j), Lp.coeFn_zero ℂ 2 μ] with y h₁ h₂
        rw [h₁,h₂,Pi.zero_apply]
        by_cases h : y ∈ S
        · have he : (u j : Lp ℂ 2 μ) y = 0 := hg0 y h j
          rw [he,mul_zero]
        rw [indicator_of_notMem h,zero_mul]
      have hzero : indL2 μ S f = 0 :=
        hu.induction_on (p := fun z : E => indL2 μ S z = 0) (⟨f,hf⟩ : E)
          (isClosed_eq ((indL2 μ S).continuous.comp continuous_subtype_val) continuous_const) hz
      have he := coeFn_indL2 hS f
      rw [hzero] at he
      filter_upwards [he,Lp.coeFn_zero ℂ 2 μ] with y h₁ h₂ hy
      rw [h₂,Pi.zero_apply,indicator_of_mem (show y ∈ S from hy),Pi.one_apply,one_mul] at h₁
      exact h₁.symm
  · refine ⟨0,measurable_zero,fun y => Or.inl rfl,?_,?_⟩
    · intro i
      simp
    · intro f hf
      exact (hn ⟨f,hf⟩).elim

end General

namespace Data

variable (D : Data n)

def Eigen (v : ι → E^2) (c : ι → ℂ) (g : D.Y → ℂ) : Prop :=
  ∀ i, ∀ᵐ y ∂D.μ, g (D.act (v i) 0 y) = c i * g y

structure Patch (v : ι → E^2) (c : ι → ℂ) where
  g : D.Y → ℂ
  meas : Measurable g
  unit : ∀ y, g y = 0 ∨ ‖g y‖ = 1
  eigen : D.Eigen v c g
  maximal : ∀ f : Lp ℂ 2 D.μ, D.Eigen v c f → ∀ᵐ y ∂D.μ, g y = 0 → f y = 0

theorem exists_patch (v : ι → E^2) (c : ι → ℂ) (hc : ∀ i, ‖c i‖ = 1) :
    Nonempty (D.Patch v c) := by
  let : MeasurableSpace.CountablyGenerated D.Y := BorelSpace.countablyGenerated
  let : SFinite D.μ := inferInstanceAs (SFinite ((volume : Measure (UnitAddTorus (Fin 2))).prod D.ν))
  let : MeasureTheory.IsSeparable D.μ := inferInstance
  let : SecondCountableTopology (Lp ℂ 2 D.μ) := inferInstance
  obtain ⟨g,hm,hu,he,hs⟩ := maximal_patch D.μ (fun i => D.act (v i) 0) c hc
  exact ⟨⟨g,hm,hu,he,hs⟩⟩

namespace Patch

variable {D} {v : ι → E^2} {c : ι → ℂ} (P : D.Patch v c)

theorem bound (y : D.Y) : ‖P.g y‖ ≤ 1 := by
  rcases P.unit y with h | h
  · simp [h]
  exact h.le

def set : Set D.Y := Function.support P.g

theorem measurableSet : MeasurableSet P.set := measurableSet_support P.meas

end Patch

end Data

end RieszBases.Suspension
