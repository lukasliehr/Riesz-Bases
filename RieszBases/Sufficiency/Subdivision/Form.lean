module

public import RieszBases.Sufficiency.Subdivision.Safety

@[expose] public section

/-!
# Adapted boxes over the mesh

Every small mesh cell contributes one box. Retained sides are the mesh
sides. An omitted direction is centered at the lifted center and clipped
to the parent box.
-/

open Filter Topology MeasureTheory Set Metric
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision

open Criterion Relations

variable {d : ℕ} {P : Set (Space d)} {B : Normal P} {T : Parent B}
  {A : Finset (Plane d)} {M h : ℝ} {p : Space d}
  {s : Finset (Placed T M)} {U : Tile d}

structure Form (s : Finset (Placed T M)) (A : Finset (Plane d)) (p : Space d)
    (U : Tile d) (h : ℝ) extends Ready s A p U h where
  large : 4 ≤ M
  scale : (chart A).scale ≤ M
  relevant : T.Relevant A
  mesh : Mesh U (chart A).keep (fun i => 2 * radius M h i)

namespace Form

variable (f : Form s A p U h)

abbrev Key := f.mesh.Key

def center (j : f.Key) := project A p (f.mesh.cell j).mid

theorem mid_mem (j : f.Key) : (f.mesh.cell j).mid ∈ U.carrier :=
  f.mesh.cell_sub j (f.mesh.cell j).mid_mem

theorem openFace (j : f.Key) : T.OpenFace A (f.center j) := f.cell.openFace _ (f.mid_mem j)

theorem center_mem (j : f.Key) : f.center j ∈ T.carrier := (f.openFace j).1.2

theorem center_kept (j : f.Key) {i : Fin d} (hi : i ∈ (chart A).keep) :
    f.center j i = (f.mesh.cell j).mid i := project_kept hi

theorem width_kept (j : f.Key) {i : Fin d} (hi : i ∈ (chart A).keep) :
    2 * radius M h i ≤ (f.mesh.cell j).width i ∧
      (f.mesh.cell j).width i ≤ 4 * radius M h i := by
  rw [f.mesh.cell_width]
  exact ⟨f.mesh.lo _ hi,(f.mesh.hi _ hi).trans_eq (by ring)⟩

include f in
theorem rpos (i : Fin d) : 0 < radius M h i := radius_pos f.large f.pos i

def boxAt (j : f.Key) (θ : ℝ) (hθ : 1 < θ) : Tile d where
  lo i := if i ∈ (chart A).keep then (f.mesh.cell j).lo i
    else max (T.lo i) (f.center j i - θ * radius M h i)
  hi i := if i ∈ (chart A).keep then (f.mesh.cell j).hi i
    else min (T.hi i) (f.center j i + θ * radius M h i)
  lt i := by
    by_cases hi : i ∈ (chart A).keep
    · simp [hi,(f.mesh.cell j).lt i]
    simp only [hi,ite_false,max_lt_iff,lt_min_iff]
    have hp := mul_pos (lt_trans zero_lt_one hθ) (f.rpos i)
    have hc := f.center_mem j i
    exact ⟨⟨T.lt i,by linarith [hc.1]⟩,⟨by linarith [hc.2],by linarith⟩⟩
  delta := T.delta

variable {θ : ℝ} (j : f.Key) (hθ : 1 < θ)

theorem lo_kept {i : Fin d} (hi : i ∈ (chart A).keep) :
    (f.boxAt j θ hθ).lo i = (f.mesh.cell j).lo i := ite_eq_left hi

theorem hi_kept {i : Fin d} (hi : i ∈ (chart A).keep) :
    (f.boxAt j θ hθ).hi i = (f.mesh.cell j).hi i := ite_eq_left hi

theorem bound_dep {i : Fin d} (hi : i ∉ (chart A).keep) {x : Space d} :
    (f.boxAt j θ hθ).lo i ≤ x i ∧ x i ≤ (f.boxAt j θ hθ).hi i ↔
      (T.lo i ≤ x i ∧ x i ≤ T.hi i) ∧ |x i - f.center j i| ≤ θ * radius M h i := by
  simp only [boxAt,hi,ite_false,max_le_iff,le_min_iff,abs_le]
  constructor
  · rintro ⟨⟨a,b⟩,c,e⟩
    exact ⟨⟨a,c⟩,by constructor <;> linarith⟩
  · rintro ⟨⟨a,b⟩,c,e⟩
    exact ⟨⟨a,by linarith⟩,b,by linarith⟩

theorem sub (x : Space d) (hx : x ∈ (f.boxAt j θ hθ).carrier) : x ∈ T.carrier := by
  intro i
  by_cases hi : i ∈ (chart A).keep
  · have hb := Tile.bounds_of_sub ((f.mesh.cell_sub j).trans f.cell.sub) i
    have hh := hx i
    rw [f.lo_kept j hθ hi,f.hi_kept j hθ hi] at hh
    exact ⟨hb.1.trans hh.1,hh.2.trans hb.2⟩
  exact ((f.bound_dep j hθ hi).mp (hx i)).1

theorem outer (hθ' : θ < 2) (x : Space d) (hx : x ∈ (f.boxAt j θ hθ).carrier) (i : Fin d) :
    |x i - f.center j i| ≤ 2 * radius M h i := by
  by_cases hi : i ∈ (chart A).keep
  · rw [f.center_kept j hi,abs_le]
    have hb := hx i
    rw [f.lo_kept j hθ hi,f.hi_kept j hθ hi] at hb
    have hh := (f.mesh.cell j).width_half i
    constructor <;> linarith [(f.width_kept j hi).2]
  exact ((f.bound_dep j hθ hi).mp (hx i)).2.trans
    (mul_le_mul_of_nonneg_right hθ'.le (f.rpos i).le)

theorem inner (x : Space d) (hx : x ∈ T.carrier) (i : Fin d)
    (hn : |x i - f.center j i| ≤ radius M h i) :
    (f.boxAt j θ hθ).lo i ≤ x i ∧ x i ≤ (f.boxAt j θ hθ).hi i := by
  by_cases hi : i ∈ (chart A).keep
  · rw [f.lo_kept j hθ hi,f.hi_kept j hθ hi]
    rw [f.center_kept j hi,abs_le] at hn
    have hh := (f.mesh.cell j).width_half i
    constructor <;> linarith [(f.width_kept j hi).1]
  exact (f.bound_dep j hθ hi).mpr
    ⟨hx i, hn.trans (le_mul_of_one_le_left (f.rpos i).le hθ.le)⟩

theorem safety (hθ' : θ < 2) {y : Space d} (hy : y ∈ (f.boxAt j θ hθ).carrier) : Safe s A y :=
  f.nearby f.large (f.mid_mem j) (f.outer j hθ hθ' y hy)

def placed (hθ' : θ < 2) : Placed T M where
  tile := f.boxAt j θ hθ
  p := f.center j
  root := (f.openFace j).1
  hit := f.relevant.hit (f.openFace j).mem
  h := h
  pos := f.pos
  sub := fun _ hx => f.sub j hθ _ hx
  inner := f.inner j hθ
  outer := f.outer j hθ hθ'
  strict := fun _ hy _ hc hn => (f.safety j hθ hθ' hy).1 _ hc
    (fun h => hn ((f.openFace j).2.symm ▸ h))

theorem cylinder_eq : cylinder (chart A).keep (f.boxAt j θ hθ) =
    cylinder (chart A).keep (f.mesh.cell j) := by
  ext x
  exact forall_congr' fun i => forall_congr' fun hi => by
    rw [f.lo_kept j hθ hi,f.hi_kept j hθ hi]

theorem sub_mesh (x : Space d) (hx : x ∈ (f.boxAt j θ hθ).carrier) :
    x ∈ (f.mesh.cell j).carrier := by
  intro i
  by_cases hi : i ∈ (chart A).keep
  · have hb := hx i
    rwa [f.lo_kept j hθ hi,f.hi_kept j hθ hi] at hb
  have he := (f.cell.full.trans (f.mesh.cell_full j)) i hi
  rw [he.1,he.2]
  exact f.sub j hθ _ hx i

theorem sub_cell : (f.boxAt j θ hθ).carrier ⊆ U.carrier :=
  fun x hx => f.mesh.cell_sub j (f.sub_mesh j hθ x hx)

theorem old_separated (hθ' : θ < 2) {R : Placed T M} (hR : R ∈ s) :
    Separated (f.boxAt j θ hθ) R.tile := by
  refine disjoint_left.mpr fun x hx hy => ?_
  have ht := (f.safety j hθ hθ' (interior_subset hx)).2 _ hR (interior_subset hy)
  exact f.cell.clear R hR ht x (interior_mono (f.sub_cell j hθ) hx)
    fun i _ => interior_subset hy i

end Form

end RieszBases.Construction.Subdivision
