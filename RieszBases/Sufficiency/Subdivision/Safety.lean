module

public import RieszBases.Sufficiency.Subdivision.Cells
public import RieszBases.Sufficiency.Subdivision.Mesh

@[expose] public section

/-!
# Uniform smallness on the lifted cell

For all the centers in a lifted grid cell there is one scale below
which no inactive constraint or old box missing the face can intervene.
-/

open Filter Topology MeasureTheory Set Metric
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision

open Criterion Relations

variable {d : ℕ} {P : Set (Space d)} {B : Normal P} {T : Parent B}
  {A : Finset (Plane d)} {M h : ℝ} {p : Space d}
  {s : Finset (Placed T M)} {U : Tile d}

/-- Conditions to be kept strict on a neighborhood of all the centers. -/
def Safe (s : Finset (Placed T M)) (A : Finset (Plane d)) (y : Space d) : Prop :=
  (∀ c ∈ T.planes, c ∉ A → ⟪c.1,y⟫ < c.2) ∧
  ∀ R ∈ s, y ∈ R.tile.carrier → Touch A R

theorem safe_open (s : Finset (Placed T M)) (A : Finset (Plane d)) :
    IsOpen {y | Safe s A y} := by
  refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
  have h : Safe s A y := hy
  have he : ∀ᶠ z in 𝓝 y, ∀ c ∈ T.planes, c ∉ A → ⟪c.1,z⟫ < c.2 := by
    rw [eventually_all_finset]
    intro c hc
    by_cases hca : c ∈ A
    · exact Eventually.of_forall fun _ h' => (h' hca).elim
    have hh : Continuous fun z : Space d => ⟪c.1,z⟫ := continuous_const.inner continuous_id
    exact (hh.continuousAt.eventually_lt continuousAt_const (h.1 c hc hca)).mono
      fun _ hz _ => hz
  have hf : ∀ᶠ z in 𝓝 y, ∀ R ∈ s, z ∈ R.tile.carrier → Touch A R := by
    rw [eventually_all_finset]
    intro R hR
    by_cases hr : y ∈ R.tile.carrier
    · exact Eventually.of_forall fun _ _ => h.2 _ hR hr
    filter_upwards [R.tile.closed.isOpen_compl.mem_nhds hr] with z hz h'
    exact (hz h').elim
  exact he.and hf

/-- Single choice of scale for a cell. -/
structure Ready (s : Finset (Placed T M)) (A : Finset (Plane d)) (p : Space d)
    (U : Tile d) (h : ℝ) : Prop where
  cell : Cell s A p U
  pos : 0 < h
  safe : ∀ x ∈ U.carrier, ∀ y, Near (2 * (M^d*h)) y (project A p x) → Safe s A y
  width : ∀ i, 2 * radius M h i ≤ U.width i

theorem eventually_ready (c : Cell s A p U) (hM : 4 ≤ M) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Ready s A p U h := by
  have hc := U.compact.image (continuous_project A p)
  have he : project A p '' U.carrier ⊆ {y | Safe s A y} := by
    rintro _ ⟨x,hx,rfl⟩
    have hm := c.openFace _ hx
    exact ⟨fun _ h₁ h₂ => hm.strict h₁ h₂,fun _ _ h₁ => ⟨_,h₁,hm.mem⟩⟩
  obtain ⟨ε,hε,hc'⟩ := hc.exists_cthickening_subset_open (safe_open s A) he
  have hh : Tendsto (fun h : ℝ => (d+1:ℝ)*(2*(M^d*h))) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun h : ℝ => (d+1:ℝ)*(2*(M^d*h)) := by fun_prop
    simpa using! (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hw : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, 2 * radius M h i ≤ U.width i := by
    rw [eventually_all]
    intro i
    have hcont : Continuous fun h : ℝ => 2 * radius M h i := by unfold radius; fun_prop
    exact ((hcont.continuousAt.eventually_lt continuousAt_const
      (show 2 * radius M 0 i < U.width i by simpa [radius] using U.width_pos i)).mono
      fun _ h₁ => h₁.le).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hw,hh.eventually (gt_mem_nhds hε)] with h hp hw hh
  have h₀ : 0 < h := hp
  have hM' : 0 < M := by linarith
  refine ⟨c,h₀,?_,hw⟩
  exact fun x hx y hy => hc' (mem_cthickening_of_dist_le y _ _ _ ⟨x,hx,rfl⟩
    ((hy.bound (by positivity)).trans hh.le))

namespace Ready

theorem mesh (q : Ready s A p U h) (hM : 4 ≤ M) :
    Nonempty (Mesh U (chart A).keep (fun i => 2 * radius M h i)) :=
  mesh_exists _ _ _ (fun i => mul_pos zero_lt_two (radius_pos hM q.pos i)) q.width

theorem nearby (q : Ready s A p U h) (hM : 4 ≤ M) {x : Space d} (hx : x ∈ U.carrier)
    {y : Space d} (hy : ∀ i, |y i - project A p x i| ≤ 2 * radius M h i) :
    Safe s A y :=
  q.safe _ hx _ (fun i => (hy i).trans
    (mul_le_mul_of_nonneg_left (radius_le hM q.pos.le i) zero_le_two))

end Ready

end RieszBases.Construction.Subdivision
