module

public import RieszBases.Sufficiency.Subdivision.Chart
public import RieszBases.Sufficiency.Subdivision.Tile

@[expose] public section

/-!
# Faces described by their active constraints

The finite set of inequalities includes the lower and upper sides of the
parent box. Larger active sets are processed first. This order includes
every proper subface before its parent.
-/

open Filter Topology MeasureTheory Set Module
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision

open Criterion Relations

variable {d : ℕ} {P : Set (Space d)}

abbrev Plane (d : ℕ) := Space d × ℝ

def active (F : Finset (Plane d)) (x : Space d) :=
  F.filter fun c => ⟪c.1,x⟫ = c.2

theorem mem_active {F : Finset (Plane d)} {x : Space d} {c : Plane d} :
    c ∈ active F x ↔ c ∈ F ∧ ⟪c.1,x⟫ = c.2 := Finset.mem_filter

def tangent (A : Finset (Plane d)) : Submodule ℝ (Space d) where
  carrier := {x | ∀ c ∈ A, ⟪c.1,x⟫ = 0}
  add_mem' := fun hx hy c h => by rw [inner_add_right,hx c h,hy c h,add_zero]
  zero_mem' := fun c _ => inner_zero_right _
  smul_mem' := fun t _ hx c h => by rw [real_inner_smul_right,hx c h,mul_zero]

def chart (A : Finset (Plane d)) : Chart (tangent A) := (chart_exists _).some

theorem sub_mem_tangent {A F : Finset (Plane d)} {x y : Space d}
    (hx : A ⊆ active F x) (hy : A ⊆ active F y) : x - y ∈ tangent A := by
  intro c hc
  rw [inner_sub_right,(mem_active.mp (hx hc)).2,(mem_active.mp (hy hc)).2,sub_self]

theorem scale_exists (F : Finset (Plane d)) :
    ∃ M : ℝ, 4 ≤ M ∧ ∀ A ⊆ F, (chart A).scale ≤ M := by
  have hb : BddAbove ((fun A => (chart A).scale) '' (F.powerset : Set (Finset (Plane d)))) :=
    (F.powerset.finite_toSet.image _).bddAbove
  obtain ⟨M,hM⟩ := hb
  exact ⟨max 4 M,le_max_left _ _,fun A hA =>
    (hM ⟨A,Finset.mem_powerset.mpr hA,rfl⟩).trans (le_max_right _ _)⟩

/-- A single parent tile with a full-dimensional intersection. -/
structure Parent (B : Normal P) extends Tile d where
  inside : (interior (P ∩ toTile.carrier)).Nonempty

namespace Parent

variable {B : Normal P} (T : Parent B)

def planes : Finset (Plane d) := by
  classical
  exact (B.D.image fun n => (n,1)) ∪
    (Finset.univ.image fun i => (-dir i,-T.lo i)) ∪
    (Finset.univ.image fun i => (dir i,T.hi i))

def body := P ∩ T.carrier

theorem mem_planes (c : Plane d) : c ∈ T.planes ↔
    (∃ n ∈ B.D, c = (n,1)) ∨ (∃ i, c = (-dir i,-T.lo i)) ∨ (∃ i, c = (dir i,T.hi i)) := by
  classical
  simp only [planes,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,or_assoc]
  simp only [eq_comm]

theorem normal_mem {n : Space d} (h : n ∈ B.D) : (n,(1:ℝ)) ∈ T.planes :=
  (T.mem_planes _).mpr (.inl ⟨n,h,rfl⟩)

theorem low_mem (i : Fin d) : (-dir i,-T.lo i) ∈ T.planes :=
  (T.mem_planes _).mpr (.inr (.inl ⟨i,rfl⟩))

theorem high_mem (i : Fin d) : (dir i,T.hi i) ∈ T.planes :=
  (T.mem_planes _).mpr (.inr (.inr ⟨i,rfl⟩))

theorem compact : IsCompact T.body := B.compact.inter_right T.closed

theorem convex : Convex ℝ T.body := B.toFaceted.convex.inter T.toTile.convex

theorem mem_body (x : Space d) : x ∈ T.body ↔ ∀ c ∈ T.planes, ⟪c.1,x⟫ ≤ c.2 := by
  constructor
  · intro hx c hc
    rcases (T.mem_planes c).mp hc with ⟨n,hn,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact (B.mem x).mp hx.1 n hn
    · simpa only [inner_neg_left,dir_inner,neg_le_neg_iff] using (hx.2 i).1
    · simpa only [dir_inner] using (hx.2 i).2
  · intro h
    refine ⟨(B.mem x).mpr fun n hn => h _ (T.normal_mem hn),fun i => ?_⟩
    have hl := h _ (T.low_mem i)
    have hu := h _ (T.high_mem i)
    simpa only [inner_neg_left,dir_inner,neg_le_neg_iff] using And.intro hl hu

theorem active_subset (x : Space d) : active T.planes x ⊆ T.planes :=
  Finset.filter_subset _ _

def face (A : Finset (Plane d)) := {x ∈ T.body | A ⊆ active T.planes x}

def OpenFace (A : Finset (Plane d)) (x : Space d) : Prop :=
  x ∈ T.body ∧ active T.planes x = A

def Relevant (A : Finset (Plane d)) : Prop :=
  (∃ x, T.OpenFace A x) ∧ ∃ n ∈ B.D, Oblique n ∧ (n,1) ∈ A

variable {T} {A : Finset (Plane d)} {x : Space d}

theorem OpenFace.mem (h : T.OpenFace A x) : x ∈ T.face A := ⟨h.1,h.2.ge⟩

theorem OpenFace.strict (h : T.OpenFace A x) {c : Plane d} (hc : c ∈ T.planes)
    (hn : c ∉ A) : ⟪c.1,x⟫ < c.2 :=
  lt_of_le_of_ne ((T.mem_body x).mp h.1 _ hc)
    fun he => hn (h.2 ▸ mem_active.mpr ⟨hc,he⟩)

theorem Relevant.subset (h : T.Relevant A) : A ⊆ T.planes := by
  obtain ⟨x,hx⟩ := h.1
  exact hx.2 ▸ T.active_subset x

theorem Relevant.hit (h : T.Relevant A) (hx : x ∈ T.face A) :
    ∃ n ∈ B.D, Oblique n ∧ x ∈ wall P n := by
  obtain ⟨n,hn,ho,ha⟩ := h.2
  exact ⟨n,hn,ho,hx.1.1,(mem_active.mp (hx.2 ha)).2⟩

theorem Relevant.closed (h : T.Relevant A) : IsClosed (T.face A) := by
  have he : T.face A = T.body ∩ ⋂ c ∈ A, {x | ⟪c.1,x⟫ = c.2} := by
    ext x
    simp only [face,mem_inter_iff,mem_ofPred,mem_iInter]
    exact and_congr_right fun _ => ⟨fun hx c hc => (mem_active.mp (hx hc)).2,
      fun hx c hc => mem_active.mpr ⟨h.subset hc,hx c hc⟩⟩
  rw [he]
  exact T.compact.isClosed.inter (isClosed_biInter fun _ _ =>
    isClosed_eq (continuous_const.inner continuous_id) continuous_const)

theorem Relevant.compact (h : T.Relevant A) : IsCompact (T.face A) :=
  T.compact.of_isClosed_subset h.closed (fun _ hx => hx.1)

theorem Relevant.proper (h : T.Relevant A) : (chart A).keep.card < d := by
  obtain ⟨p,hp⟩ := h.1
  obtain ⟨n,_,_,ha⟩ := h.2
  by_contra! hcard
  have hh : (chart A).keep = Finset.univ :=
    Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _)
      (by simpa using hcard))
  have he : (chart A).proj p = p := by
    ext i
    exact (chart A).kept p i (hh.symm ▸ Finset.mem_univ i)
  have hz := (chart A).mem p (n,1) ha
  have ho : ⟪n,p⟫ = 1 := (mem_active.mp (hp.mem.2 ha)).2
  exact one_ne_zero (ho.symm.trans (he ▸ hz))

end Parent

end RieszBases.Construction.Subdivision
