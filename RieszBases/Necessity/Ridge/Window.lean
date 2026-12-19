module

public import RieszBases.Necessity.Ridge.Regular
public import RieszBases.Necessity.Ridge.Telescope
public import RieszBases.Necessity.Ridge.Assemble

@[expose] public section

/-!
# Bounded interval words and the transverse test

A finite half-space description of the compact body can be clipped below
using compactness. Inside the body the only cuts distinguishing the two
middle terms are complements of individual transverse spectral lines.
-/

open Filter Topology Set MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Ridge

open Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} (D : Data n)

theorem cut_univ : D.cut univ = 1 := by
  refine ContinuousLinearMap.ext fun x => (D.cut_eq_iff .univ x).mpr ?_
  exact fun _ => ae_of_all _ fun _ _ => mem_univ _

theorem cut_compl {A : Set (E^(n+2))} (ha : MeasurableSet A) :
    D.cut Aᶜ = 1 - D.cut A :=
  (congrArg D.cut (compl_eq_univ_sdiff A)).trans ((D.cut_sub .univ ha (subset_univ A)).trans
    (congrArg (· - D.cut A) (cut_univ D)))

theorem word_inter {A B : Set (E^(n+2))} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (wa : D.Word (D.cut A)) (wb : D.Word (D.cut B)) : D.Word (D.cut (A ∩ B)) :=
  (congrArg D.Word (D.cut_mul ha hb)).mp (.mul wa wb)

theorem word_single (v : E^(n+2)) (b : ℝ) :
    D.Word (D.cut {x | ⟪v,x⟫ = b}) :=
  (congrArg D.Word (D.scalar_proj v (measurableSet_singleton b))).mp (.singleton _ _)

theorem word_Icc (v : E^(n+2)) {a b : ℝ} (h : a ≤ b) :
    D.Word (D.cut {x | ⟪v,x⟫ ∈ Icc a b}) :=
  (congrArg D.Word (D.scalar_proj v (show MeasurableSet (Icc a b) from measurableSet_Icc))).mp
    (.icc _ _ _ h)

theorem word_Ioo (v : E^(n+2)) {a b : ℝ} (h : a < b) :
    D.Word (D.cut {x | ⟪v,x⟫ ∈ Ioo a b}) :=
  (congrArg D.Word (D.scalar_proj v (show MeasurableSet (Ioo a b) from measurableSet_Ioo))).mp
    (.ioo _ _ _ h)

theorem word_all {ι : Type*} (s : Finset ι) (U : ι → Set (E^(n+2)))
    (hm : ∀ i, MeasurableSet (U i)) (hw : ∀ i, D.Word (D.cut (U i))) :
    D.Word (D.cut {x | ∀ i ∈ s, x ∈ U i}) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : {x | ∀ i ∈ (∅ : Finset ι), x ∈ U i} = univ := by ext; simp
    rw [he,cut_univ]; exact .one
  | @insert a s _ ih =>
    have he : {x | ∀ i ∈ insert a s, x ∈ U i} = U a ∩ {x | ∀ i ∈ s, x ∈ U i} := by
      ext; simp
    have hm' : MeasurableSet {x | ∀ i ∈ s, x ∈ U i} := by
      rw [show {x | ∀ i ∈ s, x ∈ U i} = ⋂ i ∈ s, U i by ext; simp]
      exact MeasurableSet.biInter s.countable_toSet fun i _ => hm i
    rw [he]
    exact word_inter D (hm a) hm' (hw a) ih

theorem Poly.word (P : Poly n) : D.Word (D.cut P.K) := by
  have he (v : E^(n+2)) : ∃ a : ℝ, a ≤ P.b v ∧ ∀ x ∈ P.K, a ≤ ⟪v,x⟫ := by
    obtain ⟨b,hb⟩ := (P.compact.image (continuous_const.inner continuous_id :
      Continuous fun x => ⟪v,x⟫)).bddBelow
    exact ⟨min b (P.b v),min_le_right _ _,fun x hx =>
      (min_le_left _ _).trans (hb ⟨x,hx,rfl⟩)⟩
  choose a hab ha using he
  let U := fun v => {x | ⟪v,x⟫ ∈ Icc (a v) (P.b v)}
  have hk : P.K = {x | ∀ v ∈ P.normals, x ∈ U v} := by
    ext x
    exact ⟨fun hx v hv => ⟨ha v _ hx,(P.mem _).mp hx v hv⟩,
      fun h => (P.mem _).mpr fun v hv => (h v hv).2⟩
  rw [hk]
  exact word_all D _ U (fun v => (measurable_const.inner measurable_id) measurableSet_Icc)
    (fun v => word_Icc D v (hab v))

theorem word_height (a : ℝ) : D.Word (D.cut {x | x 0 = a}) := by
  simpa only [inner_e0] using word_single D e0 a

theorem word_height_range {h : ℝ} (hh : 0 < h) :
    D.Word (D.cut {x | x 0 ∈ Ioo 0 h}) := by
  simpa only [inner_e0] using word_Ioo D e0 hh

theorem word_transverse (b : ℝ) : D.Word (D.cut {x | horizontal x = b}) := by
  have he (x : E^(n+2)) : ⟪consE 0 e0,x⟫ = horizontal x := by
    conv_lhs => rw [← consE_tailE x,inner_consE,inner_e0,zero_mul,zero_add]
    rfl
  simpa only [he] using word_single D (consE 0 e0) b

/-- Operator input obtained from the relative cutoff argument. -/
structure Transverse (M : StarSubalgebra ℂ (D.W →L[ℂ] D.W)) : Prop extends Algebra D M where
  closed : IsClosed (M : Set (D.W →L[ℂ] D.W))
  mem : words D ≤ M
  small : ∀ (v w : E^2) (a b : ℝ), (∀ z, ⟪v,z⟫ = 0 → ⟪w,z⟫ = 0 → z = 0) →
    ∀ T, D.Word T → Cancellation.Small M D.Ω (D.line v a * T * D.line w b)

theorem normal_independent {v : E^(n+2)} (hv : horizontal v ≠ 0) :
    ∀ z, ⟪lead v,z⟫ = 0 → ⟪(e0 : E^2),z⟫ = 0 → z = 0 := by
  intro z h hz
  rw [inner_e0] at hz
  have he : ⟪lead v,z⟫ = v 0 * z 0 + horizontal v * z 1 := by
    simp [PiLp.inner_apply,Fin.sum_univ_two,lead,horizontal,mul_comm]
  rw [he,hz,mul_zero,zero_add] at h
  have h₁ := (mul_eq_zero.mp h).resolve_left hv
  ext i
  fin_cases i
  · exact hz
  · exact h₁

theorem dot_lead {v : E^(n+2)} (h : tails v = 0) (x : E^(n+2)) :
    ⟪v,x⟫ = ⟪lead v,lead x⟫ := by
  rw [inner_no_tail h]
  simp [PiLp.inner_apply,Fin.sum_univ_two,lead,horizontal,mul_comm]

end RieszBases.Ridge
