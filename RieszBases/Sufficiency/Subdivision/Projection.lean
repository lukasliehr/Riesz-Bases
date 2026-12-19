module

public import RieszBases.Sufficiency.Subdivision.Lift

@[expose] public section

/-!
# Projection of a face and the old covering

The affine projection along the omitted coordinates takes values in the
active affine plane. The inverse image of the face interior is open. The
boundary of that set inside the parent box is covered, relatively, by the
cylinders from the previous boxes which meet the face.
-/

open Filter Topology MeasureTheory Set Module
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision

open Criterion Relations

variable {d : ℕ} {P : Set (Space d)} {B : Normal P} {T : Parent B}
  {A : Finset (Plane d)} {M : ℝ} {p x : Space d}

def project (A : Finset (Plane d)) (p x : Space d) := p + (chart A).proj (x-p)

theorem continuous_project (A : Finset (Plane d)) (p : Space d) : Continuous (project A p) :=
  continuous_const.add ((chart A).proj.continuous_of_finiteDimensional.comp
    (continuous_id.sub continuous_const))

theorem project_kept {i : Fin d} (hi : i ∈ (chart A).keep) :
    project A p x i = x i := by
  rw [project,PiLp.add_apply,(chart A).kept _ i hi,PiLp.sub_apply]
  ring

theorem project_eq {y : Space d} (h : ∀ i ∈ (chart A).keep, x i = y i) :
    project A p x = project A p y :=
  congrArg (p+·) ((chart A).proj_eq_of_kept fun i hi => by
    rw [PiLp.sub_apply,PiLp.sub_apply,h i hi])

theorem project_fix (hp : p ∈ T.face A) (hx : x ∈ T.face A) : project A p x = x := by
  rw [project,(chart A).fix _ (sub_mem_tangent hx.2 hp.2)]
  abel

theorem project_active (hp : p ∈ T.face A) (x : Space d) :
    A ⊆ active T.planes (project A p x) := by
  intro c hc
  have hh := mem_active.mp (hp.2 hc)
  refine mem_active.mpr ⟨hh.1,?_⟩
  rw [project,inner_add_right,hh.2,(chart A).mem _ c hc,add_zero]

theorem open_project (hp : p ∈ T.face A) :
    IsOpen {y | T.OpenFace A (project A p y)} := by
  refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
  have h : T.OpenFace A (project A p y) := hy
  have he : ∀ᶠ z in 𝓝 y, ∀ c ∈ T.planes, c ∉ A → ⟪c.1,project A p z⟫ < c.2 := by
    rw [eventually_all_finset]
    intro c hc
    by_cases hca : c ∈ A
    · exact Eventually.of_forall fun _ h' => (h' hca).elim
    have hh : Continuous fun z => ⟪c.1,project A p z⟫ :=
      continuous_const.inner (continuous_project _ _)
    exact (hh.continuousAt.eventually_lt continuousAt_const (h.strict hc hca)).mono
      fun _ hz _ => hz
  filter_upwards [he] with z hz
  refine ⟨(T.mem_body _).mpr ?_,Finset.Subset.antisymm ?_ (project_active hp z)⟩
  · intro c hc
    by_cases hca : c ∈ A
    · exact (mem_active.mp (project_active hp z hca)).2.le
    exact (hz _ hc hca).le
  · intro c hc
    exact by_contra fun hn => (hz _ (mem_active.mp hc).1 hn).ne (mem_active.mp hc).2

def splice (I : Finset (Fin d)) (x y : Space d) : Space d :=
  WithLp.toLp 2 fun i => if i ∈ I then y i else x i

theorem continuous_splice (I : Finset (Fin d)) (x : Space d) : Continuous (splice I x) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  by_cases hi : i ∈ I
  · simp only [hi,ite_true]
    exact PiLp.continuous_apply 2 _ i
  simp only [hi,ite_false]
  exact continuous_const

theorem splice_mem {I : Finset (Fin d)} {U : Tile d} {y : Space d}
    (hx : x ∈ U.carrier) (hy : y ∈ U.carrier) : splice I x y ∈ U.carrier := by
  intro i
  by_cases hi : i ∈ I
  · simpa [splice,hi] using hy i
  simpa [splice,hi] using hx i

def Covers (s : Finset (Placed T M)) (x : Space d) : Prop :=
  ∀ᶠ y in 𝓝 x, y ∈ T.carrier → ∃ U ∈ s, y ∈ U.tile.carrier

def Touch (A : Finset (Plane d)) (U : Placed T M) : Prop :=
  (U.tile.carrier ∩ T.face A).Nonempty

variable {s : Finset (Placed T M)}

theorem near_touch (hx : x ∈ T.face A) (s : Finset (Placed T M)) :
    ∀ᶠ y in 𝓝 x, ∀ U ∈ s, y ∈ U.tile.carrier → Touch A U := by
  rw [eventually_all_finset]
  intro U _
  by_cases ht : x ∈ U.tile.carrier
  · exact Eventually.of_forall fun _ _ => ⟨x,ht,hx⟩
  filter_upwards [U.tile.closed.isOpen_compl.mem_nhds ht] with y hy h
  exact (hy h).elim

theorem Covers.cylinders (hx : project A p x ∈ T.face A) (hc : Covers s (project A p x)) :
    ∀ᶠ y in 𝓝 x, y ∈ T.carrier → ∃ U ∈ s, Touch A U ∧ y ∈ cylinder (chart A).keep U.tile := by
  let I := (chart A).keep
  let z := project A p x
  have he : splice I z x = z := by
    ext i
    by_cases hi : i ∈ I
    · have h : z i = x i := project_kept hi
      simp [splice,hi,h]
    simp [splice,hi]
  have ht : Tendsto (splice I z) (𝓝 x) (𝓝 z) :=
    by simpa only [he] using (continuous_splice I z).tendsto x
  filter_upwards [ht.eventually hc,ht.eventually (near_touch hx s)] with y hy h' h
  obtain ⟨U,hU,hu⟩ := hy (splice_mem hx.1.2 h)
  refine ⟨U,hU,h' U hU hu, fun i hi => ?_⟩
  simpa [splice,I,hi] using hu i

theorem lift_cover (hp : p ∈ T.face A) (hM : 4 ≤ M) (ha : (chart A).scale ≤ M)
    (hx : T.OpenFace A x)
    (hc : ∀ y ∈ T.carrier, project A p y ∈ T.face A →
      ∃ U ∈ s, Touch A U ∧ y ∈ cylinder (chart A).keep U.tile) :
    Covers s x := by
  have he := project_fix hp hx.mem
  have he' : x ∈ {y | T.OpenFace A (project A p y)} := by
    change T.OpenFace A (project A p x)
    rwa [he]
  have hv : ∀ᶠ y in 𝓝 x, ∀ U ∈ s, Near U.h (project A p y) y := by
    rw [eventually_all_finset]
    intro U _
    have hd : Continuous fun y => dist (project A p y) y :=
      (continuous_project _ _).dist continuous_id
    filter_upwards [hd.continuousAt.eventually_lt continuousAt_const
      (show dist (project A p x) x < U.h by rw [he,dist_self]; exact U.pos)] with y hy
    exact near_of_dist_le hy.le
  filter_upwards [(open_project hp).mem_nhds he',hv] with y hy hv h
  have hm := (show T.OpenFace A (project A p y) from hy).mem
  obtain ⟨U,hU,ht,hu⟩ := hc y h hm
  exact ⟨U,hU,U.lifts hM ha (U.root_face ht) hm h (fun _ hi => project_kept hi) hu (hv U hU)⟩

end RieszBases.Construction.Subdivision
