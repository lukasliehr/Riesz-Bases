module

public import RieszBases.Sufficiency.Relations.Estimates

@[expose] public section

/-!
# Frequency patch for normalized polytopes with protected sites

This is the geometric conclusion of Proposition 3.1. The input is two
points on each upper coordinate facet with disjoint local neighborhoods
shielded from the exterior region of Z. Only the constraints on the mesh
and thickness summarized in `Scale` remain.
-/

open Set Module
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction

open Criterion Relations

variable {N d : ℕ} {a r η : ℝ} {P Z : Set (Space d)}

/-- Coordinate normals with both orientations. -/
def signedDir (j : Bool × Fin d) : Space d := if j.1 then dir j.2 else -dir j.2

theorem cube0_iff (x : Space d) :
    x ∈ cube0 d a ↔ ∀ j, ⟪x,signedDir j⟫ ≤ a := by
  constructor
  · intro hx j
    unfold signedDir
    split
    · rw [inner_dir]; exact (abs_le.mp (hx _)).2
    · rw [inner_neg_right, inner_dir]; linarith [(abs_le.mp (hx j.2)).1]
  · intro h i
    have hu := h (true,i)
    have hl := h (false,i)
    simp only [signedDir, ite_true,Bool.false_eq_true, ite_false,inner_neg_right,inner_dir] at hu hl
    exact abs_le.mpr ⟨by linarith,hu⟩

theorem shrink_peak {I : Type} {v : I → Index d} {n : Space d} {D D' : Set (Space d)}
    (H : Peak N v n a D Z) (hD : D' ⊆ D) : Nonempty (Peak N v n a D' Z) :=
  ⟨⟨H.i,H.j,H.ne,H.c,H.pos,H.top₁,H.top₂,H.le,H.only,
    fun x hx y hy => H.sep x (hD hx) y (hD hy),
    fun x hx => H.out₁ x (hD hx),fun x hx => H.out₂ x (hD hx)⟩⟩

theorem reflect_peak {I : Type} {v : I → Index d} {n : Space d}
    (H : Peak N v n a (cube0 d η) Z) (hinj : Function.Injective v)
    (hneg : ∀ i, ∃ j, v j = -v i) (hs : ∀ z ∈ Z, -z ∈ Z) :
    Nonempty (Peak N v (-n) a (cube0 d η) Z) := by
  obtain ⟨i,hi⟩ := hneg H.i
  obtain ⟨j,hj⟩ := hneg H.j
  have he (m : Index d) : ⟪scaled N (-m),-n⟫ = ⟪scaled N m,n⟫ := by
    rw [Relations.scaled_neg,inner_neg_left,inner_neg_right,neg_neg]
  have h (t : I) : ∃ t', -v t' = v t := by
    obtain ⟨t',ht⟩ := hneg t
    exact ⟨t', by rw [ht,neg_neg]⟩
  refine ⟨⟨i,j,?_,H.c,H.pos,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro hij
    exact H.ne (hinj (neg_injective (hi.symm.trans ((congrArg v hij).trans hj))))
  · rw [hi,he,H.top₁]
  · rw [hj,he,H.top₂]
  · intro t
    obtain ⟨t',ht⟩ := h t
    rw [← ht,he]
    exact H.le t'
  · intro t ht
    obtain ⟨t',heq⟩ := h t
    rw [← heq,he] at ht
    rcases H.only _ ht with rfl | rfl
    · exact Or.inl (hinj (heq.symm.trans hi.symm))
    · exact Or.inr (hinj (heq.symm.trans hj.symm))
  · intro x hx y hy hh
    apply H.sep (-x) (cube0_neg hx) (-y) (cube0_neg hy)
    rw [hi,hj,Relations.scaled_neg,Relations.scaled_neg] at hh
    have := congrArg Neg.neg hh
    simpa [add_comm] using this
  · intro x hx ht hz
    refine H.out₁ (-x) (cube0_neg hx) ?_ ?_
    · rwa [inner_neg_left,← inner_neg_right]
    · have h' := hs _ hz
      rw [hi,Relations.scaled_neg] at h'
      simpa [add_comm] using h'
  · intro x hx ht hz
    refine H.out₂ (-x) (cube0_neg hx) ?_ ?_
    · rwa [inner_neg_left,← inner_neg_right]
    · have h' := hs _ hz
      rw [hj,Relations.scaled_neg] at h'
      simpa [add_comm] using h'

theorem Sites.top (S : Sites N P Z η a) (B : Body P r) (s : Scale N r η a) (k : Fin d) :
    Nonempty (Peak N (fun i : S.points => i.val) (dir k) a (cube0 d η) Z) := by
  let i : S.points := ⟨_,S.mem B s k false⟩
  let j : S.points := ⟨_,S.mem B s k true⟩
  refine ⟨⟨i,j,?_,1-a,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro h
    apply S.sep k 0 (cube0_zero s.eta.le) 0 (cube0_zero s.eta.le)
    rw [show S.site k false = S.site k true from congrArg Subtype.val h]
  · linarith [s.lt_r B.pos,B.le]
  · rw [inner_dir]; exact S.height _ _
  · rw [inner_dir]; exact S.height _ _
  · intro t
    rw [inner_dir]
    exact (S.upper B s t.property _).1
  · intro t ht
    rw [inner_dir] at ht
    exact ((S.upper B s t.property k).2 ht).imp Subtype.ext Subtype.ext
  · exact S.sep k
  · intro x hx ht
    rw [inner_dir] at ht
    exact S.avoid k _ x hx ht
  · intro x hx ht
    rw [inner_dir] at ht
    exact S.avoid k _ x hx ht

/-- The selected sites satisfy all requirements of the algebraic patch
theorem. In particular no restriction on the fiber shift is required. -/
theorem Guards.patch (H : Guards P Z η) (B : Body P r) (s : Scale N r η a)
    (hd : 3 ≤ d) (hs : ∀ z ∈ Z, -z ∈ Z) (hZ : Z ⊆ thicken P (5*a)) :
    Nonempty (Patch N P (cube0 d a) Z) := by
  classical
  obtain ⟨S⟩ := H.sites B s
  obtain ⟨h,hb⟩ := S.bounds B s hd
  let v : S.points → Index d := Subtype.val
  have hneg (i : S.points) : ∃ j : S.points, v j = -v i := ⟨⟨_,S.neg B i.property⟩,rfl⟩
  let H' : Configuration N P (cube0 d a) Z S.points (Bool × Fin d) :=
    { v := v
      inj := Subtype.val_injective
      nz := fun i => i.property.1
      neg := hneg
      axes := fun i => ⟨⟨_,S.axis B s i⟩,rfl⟩
      h := h
      hpos := hb.pos
      upper := fun u i => hb.upper u _ i.property
      attains := fun u => by
        obtain ⟨m,hm,he⟩ := hb.attains u
        exact ⟨⟨m,hm⟩,he⟩
      η := η
      lt := s.small
      n := signedDir
      a := fun _ => a
      defA := fun x => cube0_iff x
      small := hb.small
      large := hZ.trans hb.large
      subset := (cube0_mono (by linarith [s.lt_r B.pos,s.apos] : a ≤ r)).trans B.inner
      safe := fun i => S.safe_point B i.property
      peaks := fun j => by
        obtain ⟨Hk⟩ := S.top B s j.2
        unfold signedDir
        split
        · exact shrink_peak Hk hb.bound
        · obtain ⟨Hk'⟩ := reflect_peak Hk Subtype.val_injective hneg hs
          exact shrink_peak Hk' hb.bound }
  let _ := (S.finite B s).fintype
  exact H'.patch hd s.npos

end RieszBases.Construction
