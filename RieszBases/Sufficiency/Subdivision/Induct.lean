module

public import RieszBases.Sufficiency.Subdivision.Process

@[expose] public section

/-!
# Induction over the active sets of a single parent

The remaining minimal face has the fewest active constraints. All of its
proper subfaces have already been treated. If it has no proper subface,
the inverse image of the face in the chart is open and closed, forcing
the retained coordinate set to be empty.
-/

open Filter Topology MeasureTheory Set Metric
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision

open Criterion Relations

variable {d : ℕ} {P : Set (Space d)} {B : Normal P} {T : Parent B}
  {A : Finset (Plane d)} {M : ℝ} {p : Space d}

namespace Parent

theorem Relevant.atPoint (h : T.Relevant A) (hx : p ∈ T.face A) :
    T.Relevant (active T.planes p) := by
  obtain ⟨n,hn,ho,ha⟩ := h.2
  exact ⟨⟨p,hx.1,rfl⟩,n,hn,ho,hx.2 ha⟩

theorem Relevant.keep_empty (h : T.Relevant A)
    (he : ∀ x ∈ T.face A, active T.planes x = A) :
    (chart A).keep = ∅ := by
  obtain ⟨x,hx⟩ := h.1
  let L := project A x ⁻¹' T.face A
  have hh : L = {y | T.OpenFace A (project A x y)} := by
    ext y
    exact ⟨fun hy => ⟨hy.1,he _ hy⟩,fun hy => (show T.OpenFace A _ from hy).mem⟩
  have hc : IsClopen L :=
    ⟨h.closed.preimage (continuous_project _ _),hh.symm ▸ open_project hx.mem⟩
  have hn : x ∈ L := by
    change project A x x ∈ T.face A
    rw [project_fix hx.mem hx.mem]
    exact hx.mem
  have hu := hc.eq_univ ⟨x,hn⟩
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  let z : Space d := (T.hi i + 1) • dir i
  have hz : project A x z ∈ T.face A := show z ∈ L from hu.symm ▸ mem_univ _
  have hb := (hz.1.2 i).2
  rw [project_kept hi] at hb
  simp [z,dir] at hb
  linarith

/-- The active sets currently under consideration are closed under
passing to proper subfaces. -/
structure Family (T : Parent B) (F : Finset (Finset (Plane d))) : Prop where
  rel : ∀ A ∈ F, T.Relevant A
  up : ∀ A ∈ F, ∀ C, T.Relevant C → A ⊆ C → C ∈ F

open Classical in
def relevantSets (T : Parent B) := T.planes.powerset.filter T.Relevant

theorem relevantSets_iff (T : Parent B) (A : Finset (Plane d)) :
    A ∈ T.relevantSets ↔ T.Relevant A := by
  classical
  rw [relevantSets, Finset.mem_filter,Finset.mem_powerset]
  exact ⟨And.right,fun h => ⟨h.subset,h⟩⟩

theorem all_family (T : Parent B) : T.Family T.relevantSets :=
  ⟨fun _ h => (T.relevantSets_iff _).mp h,
    fun _ _ _ h _ => (T.relevantSets_iff _).mpr h⟩

open Classical in
theorem Family.erase_min {F : Finset (Finset (Plane d))} (h : T.Family F)
    (hmin : ∀ X ∈ F, A.card ≤ X.card) :
    T.Family (F.erase A) := by
  refine ⟨fun _ hX => h.rel _ (Finset.mem_erase.mp hX).2,?_⟩
  intro X hx Y hy hxy
  obtain ⟨hne,hx'⟩ := Finset.mem_erase.mp hx
  refine Finset.mem_erase.mpr ⟨?_,h.up X hx' Y hy hxy⟩
  rintro rfl
  exact hne (Finset.eq_of_subset_of_card_le hxy (hmin X hx'))

set_option maxHeartbeats 600000 in
theorem process (hd : 3 ≤ d) (hM : 4 ≤ M)
    (hs : ∀ A ⊆ T.planes, (chart A).scale ≤ M)
    {r : ℝ} (hr : 0 < r) (F : Finset (Finset (Plane d))) (hF : T.Family F)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Stock T M, q.batch.Within r ∧ q.batch.budget < δ ∧
      (∀ A ∈ F, ∀ x ∈ T.face A, Covers q.seen x) ∧
      (F.Nonempty → q.batch.low ≠ []) ∧ (F = ∅ → q.seen = ∅) := by
  classical
  induction F using Finset.strongInductionOn generalizing δ with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with h | h
    · subst F
      exact ⟨Stock.empty T M,Batch.empty_within _,by simpa [Stock.empty,Batch.empty,Batch.budget]
        using hδ,by simp,by simp,fun _ => rfl⟩
    obtain ⟨A,hA,hmin⟩ := Finset.exists_min_image F Finset.card h
    obtain ⟨q,hqr,hqδ,hcov,hpos,he⟩ := ih (F.erase A) (Finset.erase_ssubset hA)
      (hF.erase_min hmin) (half_pos hδ)
    have ha := hF.rel _ hA
    have hu (x) (hx : x ∈ T.face A) : active T.planes x ∈ F :=
      hF.up _ hA _ (ha.atPoint hx) hx.2
    have hc : BoundaryCovered q.seen A := by
      intro x hx hne
      exact hcov _ (Finset.mem_erase.mpr ⟨hne,hu x hx⟩) _ ⟨hx.1,Finset.Subset.refl _⟩
    obtain ⟨b,hb,hb₁,hb₂,hb₃,hb₄,hb₅⟩ :=
      process_face q ha hM (hs A ha.subset) hc hr (half_pos hδ)
    refine ⟨b,hb₂ hqr,by linarith,?_,?_,fun h' => (h.ne_empty h').elim⟩
    · intro C hC x hx
      by_cases hne : C = A
      · subst C; exact hb₁ _ hx
      exact (hcov C (Finset.mem_erase.mpr ⟨hne,hC⟩) x hx).mono hb
    · intro _
      rcases (F.erase A).eq_empty_or_nonempty with h₀ | h₀
      · apply hb₅ (he h₀)
        have hk := ha.keep_empty (by
          intro x hx
          by_contra hn
          have hm := Finset.mem_erase.mpr ⟨hn,hu x hx⟩
          simp [h₀] at hm)
        rw [hk,Finset.card_empty]
        omega
      exact hb₄ (hpos h₀)

end Parent

end RieszBases.Construction.Subdivision
