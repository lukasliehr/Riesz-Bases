module

public import RieszBases.Necessity.Ridge.Window

@[expose] public section

/-!
# Comparing the middle projections

At every inequality the two endpoint conventions differ by at most
a transverse line projection. Testing against the lower source face
makes these differences small. The algebra of pairs transports the
test through finite intersections.
-/

open Filter Topology Set MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Ridge

open Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

namespace Poly

def middle (P : Poly n) (h : ℝ) (σ : Bool) : Set (E^(n+2)) :=
  {x | x ∈ P.K ∧ x 0 ∈ Ioo 0 h ∧ P.CanMove σ x}

def restriction (σ : Bool) (v : E^(n+2)) (b : ℝ) : Set (E^(n+2)) :=
  {x | ⟪v,x⟫ = b → tails v = 0 → sign σ * horizontal v ≤ 0}

theorem restriction_eq (σ : Bool) (v : E^(n+2)) (b : ℝ) :
    restriction σ v b = univ ∨
      (restriction σ v b = {x | ⟪v,x⟫ = b}ᶜ ∧ tails v = 0 ∧ horizontal v ≠ 0) := by
  by_cases ht : tails v = 0
  · rcases le_or_gt (sign σ * horizontal v) 0 with h | h
    · exact Or.inl (eq_univ_of_forall fun _ _ _ => h)
    · refine Or.inr ⟨?_,ht,right_ne_zero_of_mul h.ne'⟩
      ext x
      simp [restriction,ht,h.not_ge]
  exact Or.inl (eq_univ_of_forall fun _ _ h => (ht h).elim)

theorem measurable_restriction (σ : Bool) (v : E^(n+2)) (b : ℝ) :
    MeasurableSet (restriction σ v b) := by
  rcases restriction_eq σ v b with he | ⟨he,_,_⟩
  · rw [he]; exact .univ
  · rw [he]
    exact (measurableSet_eq_fun (measurable_const.inner measurable_id) measurable_const).compl

def restricted (P : Poly n) (s : Finset (E^(n+2))) (σ : Bool) : Set (E^(n+2)) :=
  {x | ∀ v ∈ s, x ∈ restriction σ v (P.b v)}

theorem measurable_restricted (P : Poly n) (s : Finset (E^(n+2))) (σ : Bool) :
    MeasurableSet (P.restricted s σ) := by
  have he : P.restricted s σ = ⋂ v ∈ s, restriction σ v (P.b v) := by
    ext x; simp [restricted]
  rw [he]
  exact MeasurableSet.biInter s.countable_toSet fun _ _ => measurable_restriction _ _ _

theorem middle_eq (P : Poly n) (h : ℝ) (σ : Bool) :
    P.middle h σ = (P.K ∩ {x | x 0 ∈ Ioo 0 h}) ∩ P.restricted P.normals σ := by
  ext x
  simp only [middle,restricted,CanMove,restriction,mem_ofPred,mem_inter_iff,and_assoc]

theorem measurable_middle (P : Poly n) (h : ℝ) (σ : Bool) :
    MeasurableSet (P.middle h σ) := by
  rw [P.middle_eq]
  exact (P.measurable.inter (continuous_coord0.measurable measurableSet_Ioo)).inter
    (P.measurable_restricted _ _)

end Poly

variable {D : Data n} {M : StarSubalgebra ℂ (D.W →L[ℂ] D.W)} {E : D.W →L[ℂ] D.W}

namespace Transverse

set_option maxHeartbeats 600000 in
theorem restriction (p : Transverse D M) (he : E ∈ M) (hs : D.line e0 0 * E = E)
    (σ : Bool) (v : E^(n+2)) (b : ℝ) :
    D.Word (D.cut (Poly.restriction σ v b)) ∧ ∀ T, D.Word T →
      Cancellation.Small M D.Ω ((1 - D.cut (Poly.restriction σ v b)) * T * E) := by
  rcases Poly.restriction_eq σ v b with hu | ⟨hc,ht,hr⟩
  · have h₀ := (congrArg D.cut hu).trans (cut_univ D)
    refine ⟨(congrArg D.Word h₀).mpr .one,fun T _ => ?_⟩
    have hz : (1 - D.cut (Poly.restriction σ v b)) * T * E = 0 := by
      rw [h₀,sub_self,zero_mul,zero_mul]
    exact (congrArg (Cancellation.Small M D.Ω) hz).mpr Cancellation.Small.zero
  have hm : MeasurableSet {x | ⟪v,x⟫ = b} :=
    measurableSet_eq_fun (measurable_const.inner measurable_id) measurable_const
  have hl : D.cut {x | ⟪v,x⟫ = b} = D.line (lead v) b :=
    congrArg D.cut (by ext x; simp only [lineSet,mem_ofPred,dot_lead ht x])
  rw [hc,cut_compl D hm]
  refine ⟨Data.Word.one.sub (word_single D v b),fun T hT => ?_⟩
  have h := (p.small (lead v) e0 b 0 (normal_independent hr) T hT).mul_right he
  rw [mul_assoc _ (D.line e0 0),hs] at h
  rw [sub_sub_cancel,hl]
  exact h

theorem good_restriction (p : Transverse D M) (he : E ∈ M) (hs : D.line e0 0 * E = E)
    (v : E^(n+2)) (b : ℝ) :
    GoodPair M (words D) D.Ω E (D.cut (Poly.restriction true v b))
      (D.cut (Poly.restriction false v b)) := by
  obtain ⟨w₁,h₁⟩ := p.restriction he hs true v b
  obtain ⟨w₂,h₂⟩ := p.restriction he hs false v b
  refine GoodPair.of_projection (D.isStarProjection_cut (Poly.measurable_restriction _ _ _))
    (D.isStarProjection_cut (Poly.measurable_restriction _ _ _)) w₁ w₂ ?_
  intro T hT
  have h := (h₂ T hT).sub (h₁ T hT)
  rwa [← sub_mul,← sub_mul,sub_sub_sub_cancel_left] at h

theorem good_restricted (p : Transverse D M) (he : E ∈ M) (hs : D.line e0 0 * E = E)
    (P : Poly n) (s : Finset (E^(n+2))) :
    GoodPair M (words D) D.Ω E (D.cut (P.restricted s true)) (D.cut (P.restricted s false)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hu (σ : Bool) : P.restricted ∅ σ = univ := by ext; simp [Poly.restricted]
    rw [hu,hu,cut_univ]
    exact GoodPair.diagonal (one_mem _)
  | @insert v s _ ih =>
    have h (σ : Bool) :
        D.cut (P.restricted (insert v s) σ) =
          D.cut (Poly.restriction σ v (P.b v)) * D.cut (P.restricted s σ) := by
      have hh : P.restricted (insert v s) σ =
          Poly.restriction σ v (P.b v) ∩ P.restricted s σ := by
        ext x; simp [Poly.restricted]
      exact (congrArg D.cut hh).trans (D.cut_mul (Poly.measurable_restriction _ _ _)
        (P.measurable_restricted _ _)).symm
    rw [h,h]
    exact (p.good_restriction he hs v (P.b v)).mul ih

theorem good_middle (p : Transverse D M) (he : E ∈ M) (hs : D.line e0 0 * E = E)
    (P : Poly n) {h : ℝ} (hh : 0 < h) :
    GoodPair M (words D) D.Ω E (D.cut (P.middle h true)) (D.cut (P.middle h false)) := by
  let L := P.K ∩ {x | x 0 ∈ Ioo 0 h}
  have hm : MeasurableSet {x : E^(n+2) | x 0 ∈ Ioo 0 h} :=
    continuous_coord0.measurable measurableSet_Ioo
  have hw : D.cut L ∈ words D := word_inter D P.measurable hm (P.word D) (word_height_range D hh)
  have heq (σ : Bool) : D.cut (P.middle h σ) = D.cut L * D.cut (P.restricted P.normals σ) :=
    (congrArg D.cut (P.middle_eq _ _)).trans
      (D.cut_mul (P.measurable.inter hm) (P.measurable_restricted _ _)).symm
  rw [heq,heq]
  exact (GoodPair.diagonal hw).mul (p.good_restricted he hs P _)

end Transverse

end RieszBases.Ridge
