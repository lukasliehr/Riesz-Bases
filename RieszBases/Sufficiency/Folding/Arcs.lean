module

public import RieszBases.Sufficiency.Folding.Rotate
public import RieszBases.Sufficiency.Folding.Cap
public import RieszBases.Sufficiency.Folding.Line

@[expose] public section

/-!
# Terminal cases and the one-dimensional theorem
-/

open Set MeasureTheory

noncomputable section
namespace RieszBases.Folding

variable {S : Set U}

private theorem Jumps.two (h : Jumps S) {a b : U} (hne : a ≠ b)
    (he : h.pts = {a,b}) (ha : h.c a = 1) (hb : h.c b = -1) : IsArc S := by
  have hh (t : U) : bit (t ∈ S) = h.b + (bit (a ≤ t) - bit (b ≤ t)) := by
    rw [h.eval,he,cuts,Finset.sum_filter]
    simp [hne,ha,hb,bit,sub_eq_add_neg]
    split <;> simp
  have h₀ : h.b = bit (¬a ≤ b) := by
    have h₁ := h.offset
    rcases lt_or_gt_of_ne hne with hab | hba
    · have h₂ := bit_bounds (a ∈ S)
      rw [hh] at h₂
      simp [bit,hab.not_ge,hab.le] at h₂ ⊢
      omega
    · have h₂ := bit_bounds (b ∈ S)
      rw [hh] at h₂
      simp [bit,hba.not_ge] at h₂ ⊢
      omega
  refine ⟨a,(shift a b).val,(shift a b).property.1,(shift a b).property.2.le,?_⟩
  ext t
  change t ∈ S ↔ (shift a t).val < (shift a b).val
  rw [shift_lt,← h₀,← hh,bit_eq_one]

theorem Jumps.arc (h : Jumps S) (hn : h.pts.card < 4) : IsArc S := by
  classical
  have hex (p : U) (hp : p ∈ h.pts) : h.c p = 1 ∨ h.c p = -1 :=
    (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp (h.sign p hp)
  have hz := h.total
  have h0 : h.pts.card = 0 ∨ h.pts.card = 1 ∨ h.pts.card = 2 ∨ h.pts.card = 3 := by omega
  rcases h0 with e | e | e | e
  · have hh (x : U) : bit (x ∈ S) = h.b := by
      simp [h.eval x,Finset.card_eq_zero.mp e,cuts]
    let z : U := ⟨0,le_rfl,zero_lt_one⟩
    by_cases h : h.b = 1
    · refine ⟨z,1,zero_le_one,le_rfl,?_⟩
      rw [start_full le_rfl,Set.preimage_univ]
      exact Set.eq_univ_of_forall (fun t => bit_eq_one.mp ((hh t).trans h))
    · refine ⟨z,0,le_rfl,zero_le_one,?_⟩
      rw [start_empty le_rfl, Set.preimage_empty]
      exact Set.eq_empty_of_forall_notMem fun t ht => h ((hh t).symm.trans (bit_eq_one.mpr ht))
  · obtain ⟨a,ha⟩ := Finset.card_eq_one.mp e
    have h₁ := hex a (by simp [ha])
    simp [ha] at hz
    omega
  · obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp e
    have h₁ := hex a (by simp [he])
    simp [he,hab] at hz
    rcases h₁ with ha | ha
    · exact h.two hab he ha (by omega)
    · exact h.two hab.symm (he.trans (Finset.pair_comm _ _)) (by omega) ha
  · obtain ⟨a,b,c,hab,hac,hbc,he⟩ := Finset.card_eq_three.mp e
    have h₁ := hex a (by simp [he])
    have h₂ := hex b (by simp [he])
    have h₃ := hex c (by simp [he])
    simp [he,hab,hac,hbc] at hz
    omega

theorem Jumps.line_basis (h : Jumps S) : ∃ Γ, LineBasis S Γ := by
  suffices hh : ∀ n : ℕ, ∀ T : Set U, ∀ g : Jumps T, g.pts.card = n →
      ∃ Γ, LineBasis T Γ from hh _ _ h rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T g he
    by_cases hn : 4 ≤ g.pts.card
    · obtain ⟨m,hm,hg⟩ := g.reducing_order hn
      have : NeZero m := ⟨hm.ne'⟩
      have hΓ (j : Fin m) : ∃ Γ, LineBasis (super T j) Γ := by
        obtain ⟨f,hf⟩ := hg j
        exact ih _ (hf.trans_eq he) _ f rfl
      choose Γ hΓ using hΓ
      exact ⟨_,line_fold g.measurable hΓ⟩
    · obtain ⟨Γ,hΓ⟩ := start_basis (unitMeasure.real T)
      exact ⟨_,(g.arc (not_le.mp hn)).basis hΓ⟩

theorem IsStep.line_basis (h : IsStep S) : ∃ Γ, LineBasis S Γ :=
  h.jumps.some.line_basis

end RieszBases.Folding
