module

public import RieszBases.Sufficiency.Geometry.Packet

@[expose] public section

/-!
# Removing previous families of boxes

Refine the prototype against every previously used box, pulled back by
each current translation. Retain the translates whose open cells miss
the old set. Its invariance under the facet jumps is what allows us
to discard the other translates without losing local cancellation.
-/

open Filter Topology MeasureTheory Set
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Packet

open Criterion

variable {d n : ℕ} {P : Set (Space d)} {B : Normal P}
    {x y u t : Space d}

def old (A : Fin n → Packet B) (i : Fin n) : Set (Space d) :=
  {z | ∃ j < i, z ∈ (A j).region}

theorem old_neg {A : Fin n → Packet B} {i : Fin n} (h : x ∈ old A i) : -x ∈ old A i := by
  obtain ⟨j,hj,hx⟩ := h
  exact ⟨j,hj,(A j).symm hx⟩

theorem old_jump {A : Fin n → Packet B} {i : Fin n} (hu : u ∈ B.D)
    (h : x ∈ wall P u) (hx : x ∈ old A i) : x + B.jump u ∈ old A i := by
  obtain ⟨j,hj,hx⟩ := hx
  exact ⟨j,hj,(A j).jump_mem hu h hx⟩

theorem old_cover (A : Fin n → Packet B) (i : Fin n) :
    ∃ F : Set (Brick d), F.Finite ∧ ∀ z, z ∈ old A i ↔ ∃ W ∈ F, z ∈ W.carrier := by
  let G := fun j : Fin n => fun t : Space d =>
    ({(A j).R.translate t, ((A j).R.translate t).opposite} : Set (Brick d))
  let F := ⋃ j ∈ Iio i, ⋃ t ∈ (A j).T, G j t
  refine ⟨F, (Set.finite_Iio i).biUnion fun j _ =>
    (A j).T.finite_toSet.biUnion fun t _ => (Set.finite_singleton _).insert _, ?_⟩
  intro z
  constructor
  · rintro ⟨j,hj,t,ht,h|h⟩
    · exact ⟨_,Set.mem_iUnion₂.mpr ⟨j,hj,Set.mem_iUnion₂.mpr ⟨t,ht,Or.inl rfl⟩⟩,h⟩
    · refine ⟨_,Set.mem_iUnion₂.mpr ⟨j,hj,Set.mem_iUnion₂.mpr ⟨t,ht,Or.inr rfl⟩⟩,?_⟩
      rw [Brick.carrier_opposite]
      exact h
  · rintro ⟨W,hw,hz⟩
    obtain ⟨j,hj,hw⟩ := Set.mem_iUnion₂.mp hw
    obtain ⟨t,ht,hw⟩ := Set.mem_iUnion₂.mp hw
    refine ⟨j,hj,t,ht,?_⟩
    rcases (show W = (A j).R.translate t ∨ W = ((A j).R.translate t).opposite from hw) with rfl | rfl
    · exact Or.inl hz
    · rw [Brick.carrier_opposite] at hz
      exact Or.inr hz

structure Refinement (A : Fin n → Packet B) (i : Fin n) where
  cells : Finset (Brick d)
  sub : ∀ R ∈ cells, R.carrier ⊆ (A i).R.carrier
  unique : ∀ R ∈ cells, ∀ R' ∈ cells, ∀ z ∈ R.core, z ∈ R'.core → R = R'
  uniform : ∀ R ∈ cells, ∀ t ∈ (A i).T,
    (R.translate t).carrier ⊆ old A i ∨ Disjoint (R.translate t).core (old A i)
  covers : ∀ᵐ z ∂volume, z ∈ (A i).R.carrier → ∃ R ∈ cells, z ∈ R.core

theorem refine_exists (A : Fin n → Packet B) (i : Fin n) : Nonempty (Refinement A i) := by
  classical
  obtain ⟨F,hF,h⟩ := old_cover A i
  have hf := (A i).T.finite_toSet.biUnion fun t _ => hF.image (fun W => W.translate (-t))
  obtain ⟨cells,hc,hm,hu,ha⟩ := (A i).R.refine_by hf
  refine ⟨⟨cells,hc,hu,?_,ha⟩⟩
  intro R hR t ht
  by_cases hd : Disjoint (R.translate t).core (old A i)
  · exact Or.inr hd
  left
  obtain ⟨x,hx,hx'⟩ := Set.not_disjoint_iff.mp hd
  obtain ⟨W,hW,hw⟩ := (h x).mp hx'
  rw [Brick.core_translate,mem_move] at hx
  have hs : R.carrier ⊆ (W.translate (-t)).carrier := by
    refine hm _ hR _ (Set.mem_iUnion₂.mpr ⟨t,ht,Set.mem_image_of_mem _ hW⟩) _ hx ?_
    rwa [Brick.carrier_translate,mem_move,sub_neg_eq_add,sub_add_cancel]
  intro y hy
  rw [Brick.carrier_translate,mem_move] at hy
  have hh := hs hy
  rw [Brick.carrier_translate,mem_move,sub_neg_eq_add,sub_add_cancel] at hh
  exact (h y).mpr ⟨W,hW,hh⟩

namespace Refinement

variable {A : Fin n → Packet B} {i : Fin n} (R : Refinement A i)

open scoped Classical in
def retained (_R : Refinement A i) (Q : Brick d) : Finset (Space d) :=
  (A i).T.filter fun t => Disjoint (Q.translate t).core (old A i)

theorem mem_retained {Q : Brick d} :
    t ∈ R.retained Q ↔ t ∈ (A i).T ∧ Disjoint (Q.translate t).core (old A i) :=
  by classical exact Finset.mem_filter

theorem retain_of_not_old {Q : Brick d} (hQ : Q ∈ R.cells)
    (ht : t ∈ (A i).T) (hx : x ∈ (Q.translate t).carrier) (ho : x ∉ old A i) :
    t ∈ R.retained Q := by
  rcases R.uniform Q hQ t ht with h | h
  · exact (ho (h hx)).elim
  exact R.mem_retained.mpr ⟨ht,h⟩

theorem closed {Q : Brick d} (hQ : Q ∈ R.cells) : B.ClosedOn (R.retained Q) Q.core := by
  intro t ht n hn z hz hw
  obtain ⟨h₁,h₂⟩ := R.mem_retained.mp ht
  have hj := (A i).stable t h₁ n hn z (R.sub Q hQ (Q.sub hz)) hw
  have hno : z+t ∉ old A i := Set.disjoint_left.mp h₂ ((Q.core_mem_move _ z).mpr hz)
  refine R.retain_of_not_old hQ hj ((Q.carrier_mem_move _ z).mpr (Q.sub hz)) ?_
  intro hold
  rw [← add_assoc] at hold
  have h := old_jump (B.neg _ hn) ((B.jump_spec hn _).mp hw) hold
  rw [B.jump_neg hn,add_neg_cancel_right] at h
  exact hno h

theorem core_sub {Q : Brick d} (hQ : Q ∈ R.cells) (t : Space d) :
    (Q.translate t).core ⊆ ((A i).R.translate t).core := by
  rw [← Brick.interior_eq,← Brick.interior_eq,Brick.carrier_translate,Brick.carrier_translate]
  exact interior_mono (Set.image_mono (R.sub _ hQ))

theorem mem_region {Q : Brick d} (hQ : Q ∈ R.cells) (ht : t ∈ R.retained Q)
    (hx : x ∈ (Q.translate t).core) : x ∈ (A i).region :=
  ⟨t,(R.mem_retained.mp ht).1,Or.inl (((A i).R.translate t).sub (R.core_sub hQ _ hx))⟩

theorem ae_cover :
    ∀ᵐ z ∂volume, z ∈ (A i).region → z ∉ old A i →
      ∃ Q ∈ R.cells, ∃ t ∈ R.retained Q,
        z ∈ (Q.translate t).core ∨ -z ∈ (Q.translate t).core := by
  have h₁ : ∀ᵐ z ∂volume, ∀ t ∈ (A i).T, z ∈ ((A i).R.translate t).carrier → z ∉ old A i →
      ∃ Q ∈ R.cells, t ∈ R.retained Q ∧ z ∈ (Q.translate t).core := by
    rw [eventually_all_finset]
    intro t ht
    filter_upwards [(measurePreserving_sub_right volume t).quasiMeasurePreserving.ae R.covers]
      with z hz h ho
    rw [Brick.carrier_translate,mem_move] at h
    obtain ⟨Q,hQ,hx⟩ := hz h
    have hh : z ∈ (Q.translate t).core := by rwa [Brick.core_translate,mem_move]
    exact ⟨Q,hQ,R.retain_of_not_old hQ ht ((Q.translate t).sub hh) ho,hh⟩
  filter_upwards [h₁,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h₁]
    with z h h' hz ho
  obtain ⟨t,ht,hz|hz⟩ := hz
  · obtain ⟨Q,hQ,h₁,h₂⟩ := h t ht hz ho
    exact ⟨Q,hQ,t,h₁,Or.inl h₂⟩
  · have hno : -z ∉ old A i := fun h => ho (by simpa using old_neg h)
    obtain ⟨Q,hQ,h₁,h₂⟩ := h' t ht hz hno
    exact ⟨Q,hQ,t,h₁,Or.inr h₂⟩

end Refinement
end RieszBases.Construction.Packet
