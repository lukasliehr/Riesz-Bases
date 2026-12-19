module

public import RieszBases.Sufficiency.Cuts.Jobs
public import RieszBases.Sufficiency.Cuts.Admissible

@[expose] public section

/-!
# Allocated requests implement the prescribed tests
-/

open Set MeasureTheory Filter

noncomputable section
namespace RieszBases.Cuts

open Criterion Construction

variable {N d K J : ℕ} {a η ε τ δ c : ℝ} {P : Set (Space d)} {B : Normal P}
    {C : Centers B η} {S : State d} {f : Frame d} {M : Bank C a}
    {L : Plan d J} {R : Fin J → ℝ}

theorem last_site (ha : 0 < a) {p : Site C a f} (h : Blank p S) :
    ∃ t : Space d, ∀ x ∈ cube0 d a, p.atSite (x+t) ∧ x+t ∉ S.occupied P := by
  let z : Space d := WithLp.toLp 2 (fun i => signed (f.2 i) (2*a))
  refine ⟨p.center + z,fun x hx => ?_⟩
  have hn : p.atSite (x + (p.center + z)) := by
    intro i
    rw [PiLp.add_apply,PiLp.add_apply,show x i + (p.center i + z i) - p.center i =
      x i + z i by ring]
    have hz : |z i| = 2*a := by
      change |signed (f.2 i) (2*a)| = _
      cases f.2 i <;> simp [signed,abs_of_pos (by positivity : 0 < 2*a)]
    exact (abs_add_le _ _).trans (by linarith [hx i])
  refine ⟨hn,fun hx' => ?_⟩
  have he := h _ hn hx'
  rw [Frame.height,Frame.proj_add,Frame.proj_add,p.face,
    show f.proj z f.axis = 2*a from signed_involutive _ _] at he
  have hh := hx f.axis
  rw [← f.abs_proj] at hh
  linarith [(abs_le.mp hh).1]

structure Allocation (M : Bank C a) (S : State d) (N : ℕ) (ε : ℝ)
    (L : Plan d J) (R : Fin J → ℝ) where
  tile : ∀ f, L.Filtered f → Tile f a
  disjoint : ∀ f i j, i ≠ j → ∀ x, (tile f i).inside (M.port f 0) x →
    (tile f j).inside (M.port f 0) x → False
  loc : ∀ f, L.Filtered f → Index d
  land : ∀ f i, ∀ x ∈ L.W i.val.1, (tile f i).inside (M.port f 0) (x + scaled N (loc f i))
  reads : ∀ f i, (L.requests R f i).reads f ε (S.occupied P) N (loc f i)
  finalFrame : Frame d
  t : Space d
  final : ∀ x ∈ cube0 d a, (M.port finalFrame 4).atSite (x+t) ∧ x+t ∉ S.occupied P

namespace Allocation

variable (D : Allocation M S N ε L R)

def slotSet (j : Fin J) := {l | ∃ f, ∃ i : L.Filtered f, i.val.1 = j ∧ D.loc f i = l}

theorem slot_finite (j : Fin J) : (D.slotSet j).Finite := by
  classical
  refine (Set.finite_range (fun p : Σ f, L.Filtered f => D.loc p.1 p.2)).subset ?_
  rintro _ ⟨f,i,_,rfl⟩
  exact ⟨⟨f,i⟩,rfl⟩

def Q (j : Fin J) : Finset (Index d) := (D.slot_finite j).toFinset

theorem mem_Q {j : Fin J} {l : Index d} :
    l ∈ D.Q j ↔ ∃ f, ∃ i : L.Filtered f, i.val.1 = j ∧ D.loc f i = l :=
  (D.slot_finite j).mem_toFinset

theorem test (h : L.Budget R c δ ε K) (j : Fin J) (x : Space d) (hx : x ∈ L.W j) :
    x ∈ L.V j ↔ ∀ l ∈ D.Q j, x + scaled N l ∈ S.occupied P := by
  classical
  have read (t : L.tests j) (ht : ¬∀ z ∈ L.W j, t.val.accepts z) :
      t.val.accepts x ↔ ∀ s : Bool,
        x + scaled N (D.loc t.val.frame ⟨⟨j,t,s⟩,ht,rfl⟩) ∈ S.occupied P :=
    Plan.data_accepts R (h.width _ _ t.property) (fun s =>
      D.reads t.val.frame ⟨⟨j,t,s⟩,ht,rfl⟩) hx
  constructor
  · intro hu l hl
    obtain ⟨f,⟨⟨i,t,s⟩,ht,hf⟩,e,rfl⟩ := D.mem_Q.mp hl
    change i = j at e
    change t.val.frame = f at hf
    subst i f
    exact (read t ht).mp (hu.2 _ t.property) s
  · intro hu
    refine ⟨hx,fun t ht => ?_⟩
    by_cases h : ∀ z ∈ L.W j, t.accepts z
    · exact h x hx
    apply (read ⟨t,ht⟩ h).mpr
    exact fun s => hu _ (D.mem_Q.mpr ⟨t.frame,⟨⟨j,⟨t,ht⟩,s⟩,h,rfl⟩,rfl,rfl⟩)


theorem locations {j : Fin (J+1)} {s : Bool} {l : Index d} {z : Space d}
    (h : SiteUse L a N D.Q D.t j s l z) :
    (∃ f, ∃ i : L.Filtered f, j = i.val.1.castSucc ∧ l = D.loc f i ∧
      (D.tile f i).inside (M.port f 0) (signed s z)) ∨
    j = Fin.last J ∧ l = 0 ∧ (M.port D.finalFrame 4).atSite (signed s z) := by
  rcases h with ⟨k,rfl,hl,hk⟩ | ⟨rfl,rfl,hk⟩
  · obtain ⟨f,i,hi,rfl⟩ := D.mem_Q.mp hl
    subst k
    exact .inl ⟨f,i,rfl,rfl,by simpa using D.land f i _ hk⟩
  · exact .inr ⟨rfl,rfl,by simpa using (D.final _ hk).1⟩

theorem hit (ha : 0 ≤ a) (j : Fin (J+1)) (s : Bool) (l : Index d) (z : Space d)
    (h : SiteUse L a N D.Q D.t j s l z) : z ∈ C.enlarged a ∧ C.testZone z := by
  have aux {f} (p : Site C a f) (hp : p.atSite (signed s z)) :
      z ∈ C.enlarged a ∧ C.testZone z := by
    have hu := p.zone _ hp
    cases s
    · exact ⟨(mem_signed (C.neg_enlarged a) false z).mp (hu.enlarged ha),
        by simpa [signed] using hu.opposite.test⟩
    · exact ⟨hu.enlarged ha,hu.test⟩
  rcases D.locations h with ⟨f,i,_,_,hp⟩ | ⟨_,_,hp⟩
  · exact aux _ hp.1
  · exact aux _ hp

theorem ready (ha : 0 ≤ a) (h : L.Budget R c δ ε K) :
    Ready C a N L S D.Q D.t := by
  refine ⟨D.test h,D.hit ha,?_,fun z hz => (D.final _ hz).2⟩
  intro j s l k r u z hj hk
  rcases D.locations hj with ⟨f,i,rfl,rfl,hi⟩ | ⟨rfl,rfl,hi⟩ <;>
    rcases D.locations hk with ⟨g,i',rfl,rfl,hi'⟩ | ⟨rfl,rfl,hi'⟩
  · obtain ⟨rfl,_,rfl⟩ := M.unique hi.1 hi'.1
    have he : i = i' := by
      by_contra hn
      exact D.disjoint f _ _ hn _ hi hi'
    subst i'
    exact ⟨rfl,rfl,rfl⟩
  · have := (M.unique hi.1 hi').2.1
    contradiction
  · have := (M.unique hi hi'.1).2.1
    contradiction
  · exact ⟨rfl,(M.unique hi hi').2.2,rfl⟩

end Allocation
end RieszBases.Cuts
