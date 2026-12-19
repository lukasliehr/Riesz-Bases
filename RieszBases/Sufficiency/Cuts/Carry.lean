module

public import RieszBases.Sufficiency.Cuts.Pivots

@[expose] public section

/-!
# Prepending a simple step

The relative admissibility predicate starts with an arbitrary occupied
set. One simple step changes the starting span to that of the enlarged
occupied set. The layer it removes has zero charge.
-/
open Set MeasureTheory Filter Module

noncomputable section
namespace RieszBases.Cuts

open Criterion Construction

variable {N d J K : ℕ} {a η : ℝ} {P A Z O : Set (Space d)}
    {B : Normal P} {C : Centers B η} {S : State d}

def past (R : Steps d K) (H : Patch N P A Z) (O : Set (Space d))
    (j : Fin K) (y : Space d) :=
  occupiedSpan H O y ⊔ Submodule.span ℂ {f | ∃ k : Fin K, k < j ∧
    ∃ i ∈ R.added N k y, R.column H k i = f}

structure Continues (R : Steps d K) (H : Patch N P A Z) (S : State d) : Prop where
  start : R.U 0 = S.U
  finish : R.U (Fin.last K) = ∅
  nested : Antitone R.U
  measurable : ∀ i, MeasurableSet (R.U i)
  independent : ∀ j, ∀ᵐ y ∂volume.restrict (cube N d),
    LinearIndependent ℂ (fun i : R.added N j y =>
      (past R H (S.occupied P) j y).mkQ (R.column H j i))
  remains : ∀ j, ∀ᵐ y ∂volume.restrict (cube N d),
    ∀ i, R.undo N j y i ∈ R.U j.succ → R.column H j i ∈ past R H (S.occupied P) j y

def Carries (L : Plan d J) (H : Patch N P A Z) (S : State d) : Prop :=
  ∃ (K : ℕ) (R : Steps d K), Continues R H S ∧
    ∀ {G : Type} [AddCommMonoid G] (f : Space d → Set (Space d) → G),
      (∀ t S, BoxStep S → f t S = 0) →
      ∑ i, f (R.t i) (R.layer i) = ∑ j, f (L.t j) (L.layer j)

def prepend (S : State d) (t : Space d) (R : Steps d K) : Steps d (K+1) :=
  ⟨Fin.cons S.U R.U,Fin.cons t R.t,Fin.cons {0} R.Λ⟩

namespace prepend
variable (S : State d) (t : Space d) (R : Steps d K)
    (H : Patch N P A Z) (y : Space d)

theorem layer (j : Fin K) : (prepend S t R).layer j.succ = R.layer j := by
  simp [Steps.layer,prepend]

theorem added (j : Fin K) : (prepend S t R).added N j.succ y = R.added N j y := by
  rw [Steps.added,layer]
  ext i
  simp [Steps.added,Steps.undo,prepend]

theorem col (j : Fin K) (i : Bool × Index d) :
    (prepend S t R).column H j.succ i = R.column H j i := by
  simp [Steps.column,prepend]

theorem col_zero (i : Bool × Index d) :
    (prepend S t R).column H 0 i = Steps.mono H i.2 := by
  rcases i with ⟨s,m⟩
  cases s <;> simp [Steps.column,prepend,signed]

theorem prior_zero (O : Set (Space d)) :
    past (prepend S t R) H O 0 y = occupiedSpan H O y := by
  simp [past]

theorem first_iff (hs : R.U 0 = (S.shoot P t).U) (s : Bool) (m : Index d) :
    (s,m) ∈ (prepend S t R).added N 0 y ↔
      signed s (y + scaled N m) - t ∈ S.U ∧ signed s (y + scaled N m) ∉ S.occupied P := by
  change _ ∈ (prepend S t R).layer 0 ↔ _
  simp [Steps.undo,Steps.layer,prepend,hs,State.shoot]


theorem span_first (hr : Reach C a S) (hs : R.U 0 = (S.shoot P t).U) :
    occupiedSpan H (S.occupied P) y ⊔ Submodule.span ℂ
      ((prepend S t R).column H 0 '' (prepend S t R).added N 0 y) =
      occupiedSpan H ((S.shoot P t).occupied P) y := by
  refine le_antisymm (sup_le (Submodule.span_mono (Set.image_mono ?_))
    (Submodule.span_le.mpr ?_)) (Submodule.span_le.mpr ?_)
  · intro m hm
    exact (S.shoot_mem _ _).mpr (.inl hm)
  · rintro _ ⟨⟨s,m⟩,hm,rfl⟩
    rw [col_zero]
    have h := ((first_iff S t R y hs s m).mp hm).1
    apply mono_mem
    rw [State.shoot_mem]
    cases s
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  · rintro _ ⟨m,hm,rfl⟩
    by_cases h : y + scaled N m ∈ S.occupied P
    · exact Submodule.mem_sup_left (mono_mem H h)
    have h' := ((S.shoot_mem _ _).mp hm).resolve_left h
    obtain ⟨s,hs'⟩ : ∃ s, signed s (y + scaled N m) - t ∈ S.U :=
      h'.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
    have hh := (first_iff S t R y hs s m).mpr
      ⟨hs',fun he => h ((mem_signed hr.symmetric _ _).mp he)⟩
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨_,hh,col_zero S t R H _⟩)

theorem prior_succ (hr : Reach C a S) (hs : R.U 0 = (S.shoot P t).U) (j : Fin K) :
    past (prepend S t R) H (S.occupied P) j.succ y =
    past R H ((S.shoot P t).occupied P) j y := by
  unfold past
  rw [← span_first S t R H y hr hs,sup_assoc,← Submodule.span_union]
  congr 2
  ext f
  constructor
  · rintro ⟨k,hk,i,hi,rfl⟩
    cases k using Fin.cases with
    | zero => exact Or.inl ⟨i,hi,rfl⟩
    | succ k =>
      rw [added] at hi
      exact Or.inr ⟨k,Fin.succ_lt_succ_iff.mp hk,i,hi,(col S t R H k i).symm⟩
  · rintro (⟨i,hi,rfl⟩|⟨k,hk,i,hi,rfl⟩)
    · exact ⟨0,Fin.succ_pos _,i,hi,rfl⟩
    · exact ⟨k.succ,Fin.succ_lt_succ_iff.mpr hk,i,by rwa [added],col _ _ _ _ _ _⟩


theorem combined {H : Patch N P A (C.enlarged a)} (ha : 0 ≤ a)
    (hr : Reach C a S) (i : Fin d) (s : Bool)
    (hz : ∀ x ∈ S.U, Zone C a i s (x+t))
    (h : Continues R H (S.shoot P t)) : Continues (prepend S t R) H S := by
  refine ⟨by simp [prepend],?_,?_,?_,?_,?_⟩
  · rw [show Fin.last (K+1) = (Fin.last K).succ from rfl]
    simp [prepend,h.finish]
  · intro j k hjk
    cases j using Fin.cases with
    | zero =>
      cases k using Fin.cases with
      | zero => exact le_rfl
      | succ k =>
        simp only [prepend,Fin.cons_zero,Fin.cons_succ]
        exact (h.nested (Fin.zero_le k)).trans (by rw [h.start]; exact fun _ hx => hx.1)
    | succ j =>
      cases k using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ (Fin.succ_pos j |>.trans_le hjk)).elim
      | succ k =>
        simp only [prepend,Fin.cons_succ]
        exact h.nested (Fin.succ_le_succ_iff.mp hjk)
  · intro j
    cases j using Fin.cases with
    | zero => simpa [prepend] using hr.measurable.1
    | succ j => simpa [prepend] using h.measurable j
  · intro j
    cases j using Fin.cases with
    | succ j =>
      filter_upwards [h.independent j] with y hy
      rw [prior_succ _ _ _ _ _ hr h.start]
      simp_rw [col]
      rw [added]
      exact hy
    | zero =>
      refine Eventually.of_forall fun y => ?_
      rw [prior_zero]
      have hZ (r : (prepend S t R).added N 0 y) :
          Zone C a i s (signed r.val.1 (y + scaled N r.val.2)) := by
        have h₁ := ((first_iff S t R y h.start _ _).mp r.property).1
        simpa using hz _ h₁
      have hY (r : (prepend S t R).added N 0 y) :
          y + scaled N r.val.2 ∈ C.enlarged a \ S.occupied P := by
        have h₂ := ((first_iff S t R y h.start _ _).mp r.property).2
        exact ⟨(mem_signed (C.neg_enlarged a) _ _).mp ((hZ r).enlarged ha),
          fun hw => h₂ ((mem_signed hr.symmetric _ _).mpr hw)⟩
      apply quotient_independent _ _ (fun _ => True)
      intro r
      obtain ⟨ℓ,hℓ,he⟩ := private_exponent H (show P ⊆ S.occupied P from Set.subset_union_left)
        (hr.inside ha).1 y _ (hY r)
      refine ⟨ℓ,hℓ,?_,?_⟩
      · rw [col_zero,he _ (hY r).1,ite_eq_left rfl]
        exact one_ne_zero
      · intro w hne _
        rw [col_zero,he _ (hY w).1]
        apply ite_eq_right
        intro heq
        have h₁ := hZ r
        have h₂ := hZ w
        rw [heq] at h₁
        by_cases h : r.val.1 = w.val.1
        · exact hne (Subtype.ext (Prod.ext h heq))
        have hm : signed w.val.1 (y + scaled N w.val.2) =
            -signed r.val.1 (y + scaled N w.val.2) := by
          cases h' : w.val.1 <;> cases h'' : r.val.1 <;> simp [h',h'',signed] at h ⊢
        exact h₁.separate (hm ▸ h₂)
  · intro j
    cases j using Fin.cases with
    | succ j =>
      filter_upwards [h.remains j] with y hy
      rw [prior_succ _ _ _ _ _ hr h.start]
      intro k hk
      rw [col]
      exact hy k (by simpa [Steps.undo,prepend] using hk)
    | zero =>
      refine Eventually.of_forall fun y i hi => ?_
      rw [prior_zero,col_zero]
      have he : signed i.1 (y + scaled N i.2) ∈ S.occupied P := by
        simp [Steps.undo,prepend,h.start,State.shoot] at hi
        exact hi.2
      exact mono_mem H ((mem_signed hr.symmetric _ _).mp he)

end prepend


theorem Reach.realized {H : Patch N P (cube0 d a) (C.enlarged a)} {L : Plan d J}
    (hr : Reach C a S) (ha : 0 ≤ a) (h : Carries L H S) : L.Realized H := by
  induction hr with
  | start =>
    obtain ⟨K,R,hR,hcount⟩ := h
    refine ⟨K,R,⟨hR.start,hR.finish,hR.nested,hR.measurable,?_,?_⟩,hcount⟩
    · intro j
      have he : (State.start d a).occupied P = P := Set.union_empty _
      have hn := hR.independent j
      rw [he] at hn
      exact hn
    · intro j
      have he : (State.start d a).occupied P = P := Set.union_empty _
      have hn := hR.remains j
      rw [he] at hn
      exact hn
  | @shoot S hr t i s hz ih =>
    obtain ⟨K,R,hR,hcount⟩ := h
    refine ih ⟨K+1,prepend S t R,prepend.combined S t R ha hr i s hz hR,?_⟩
    intro G _ f hf
    have h₁ : BoxStep ((prepend S t R).layer 0) := by
      simpa [Steps.layer,prepend,hR.start] using hr.regular.1.sdiff
        (hr.shoot t i s hz).regular.1
    rw [Fin.sum_univ_succ,hf _ _ h₁,zero_add,← hcount f hf]
    simp_rw [prepend.layer]
    simp [prepend]

end RieszBases.Cuts
