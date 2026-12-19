module

public import RieszBases.Sufficiency.Geometry.Coordinates
public import RieszBases.Sufficiency.Geometry.Neighborhood
public import RieszBases.Sufficiency.Relations.PatchGeometry

@[expose] public section

/-!
# Neighborhoods for the coordinate and oblique tests

For each coordinate choose an interior point of its upper facet. In a
small box around this point membership in the polytope is a single
coordinate inequality. These boxes contain all the coordinate tests.
The exterior oblique tests take place away from the boxes.
-/

open Filter Topology Set Module
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction

open Criterion Relations

variable {N d : ℕ} {a r η : ℝ} {P : Set (Space d)}

theorem dir_ne {i j : Fin d} (h : i ≠ j) : dir i ≠ dir j := by
  intro he
  have hh := congrArg (fun x : Space d => x i) he
  simp [dir,h] at hh

theorem neg_dir_ne (i j : Fin d) : -dir i ≠ dir j := by
  intro he
  have hh := congrArg (fun x : Space d => x i) he
  rcases eq_or_ne i j with rfl | h
  · norm_num [dir] at hh
  · simp [dir,h] at hh

theorem dir_inner (x : Space d) (i : Fin d) : ⟪dir i,x⟫ = x i := by
  rw [real_inner_comm,inner_dir]

def Oblique (n : Space d) : Prop := ∀ i, n ≠ dir i ∧ n ≠ -dir i

/-- Uniform local charts for all positive coordinate facets. -/
structure Centers (B : Normal P) (η : ℝ) where
  c : Fin d → Space d
  pos : 0 < η
  small : 24 * η < 1
  onFace : ∀ i, c i i = 1
  margin : ∀ i j, j ≠ i → |c i j| ≤ 1 - 12*η
  strict : ∀ i y, Near (12*η) y (c i) → ∀ u ∈ B.D, u ≠ dir i → ⟪u,y⟫ < 1

namespace Normal

variable (B : Normal P)

include B in
theorem outer {x : Space d} (hx : x ∈ P) (j : Fin d) : |x j| ≤ 1 := by
  have hu := (B.mem x).mp hx _ (B.axes j)
  have hl := (B.mem x).mp hx _ (B.neg _ (B.axes j))
  rw [dir_inner] at hu
  rw [inner_neg_left,dir_inner] at hl
  exact abs_le.mpr ⟨by linarith,hu⟩

include B in
theorem body : ∃ r : ℝ, Body P r := by
  have h : ∀ᶠ z in 𝓝 (0 : Space d), z ∈ P := mem_interior_iff_mem_nhds.mp B.origin_interior
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 := by
    filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
      nhdsWithin_le_nhds] with _ hl hu using ⟨hl,hu⟩
  obtain ⟨r,hc,hpos,hle⟩ := ((eventually_near h).and ht).exists
  exact ⟨r,B.convex,B.sym,fun _ hz => hc _ (cube0_iff_near.mp hz),fun _ hx => B.outer hx,
    hpos,hle.le⟩

theorem centers : ∃ η, Nonempty (Centers B η) := by
  classical
  choose c hc hstrict using fun i => B.clean _ (B.axes i)
  have hface (i : Fin d) : c i i = 1 := by rw [← dir_inner]; exact hc _
  have hmargin (i j : Fin d) (hne : j ≠ i) : |c i j| < 1 := by
    have hu := hstrict i _ (B.axes j) (dir_ne hne)
    have hl := hstrict i _ (B.neg _ (B.axes j)) (neg_dir_ne _ _)
    rw [dir_inner] at hu
    rw [inner_neg_left,dir_inner] at hl
    exact abs_lt.mpr ⟨by linarith,hu⟩
  have h₁ : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ i j, j ≠ i → |c i j| ≤ 1-12*η := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases h : j = i
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    have hh := hmargin i j h
    filter_upwards [((gt_mem_nhds (show (0 : ℝ) < (1-|c i j|)/12 by linarith)).filter_mono
      nhdsWithin_le_nhds)] with η hη
    intro _
    linarith
  have h₂ : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ i y, Near (12*η) y (c i) →
      ∀ u ∈ B.D, u ≠ dir i → ⟪u,y⟫ < 1 := by
    rw [eventually_all]
    intro i
    apply eventually_scaled_near _ (by norm_num)
    rw [eventually_all_finset]
    intro u hu
    by_cases h : u = dir i
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    have hc' : Continuous (fun x => ⟪u,x⟫) := continuous_const.inner continuous_id
    filter_upwards [hc'.continuousAt.eventually_lt continuousAt_const (hstrict i _ hu h)]
      with x hx using fun _ => hx
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1/24 := by
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds (show (0 : ℝ) < 1/24 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with t h₁ h₂ using ⟨h₁,h₂⟩
  obtain ⟨η,hm,hu,hp,he⟩ := (h₁.and (h₂.and ht)).exists
  exact ⟨η,⟨⟨c,hp,by linarith,hface,hm,hu⟩⟩⟩

end Normal

namespace Centers

variable {B : Normal P} (C : Centers B η)

theorem chart {i : Fin d} {y : Space d} (h : Near (12*η) y (C.c i)) : y ∈ P ↔ y i ≤ 1 := by
  refine ⟨fun hy => (abs_le.mp (B.outer hy i)).2,fun hy => (B.mem y).mpr fun n hn => ?_⟩
  rcases eq_or_ne n (dir i) with rfl | he
  · rwa [dir_inner]
  exact (C.strict _ _ h n hn he).le

/-- Both signs of the small coordinate charts. -/
def testZone (x : Space d) : Prop := ∃ i, Near η x (C.c i) ∨ Near η (-x) (C.c i)

/-- The open set available to test the oblique facets. -/
def away : Set (Space d) :=
  {x | ∀ i, ¬ Near (8*η) x (C.c i) ∧ ¬ Near (8*η) (-x) (C.c i)}

theorem isOpen_away : IsOpen C.away := by
  have he : C.away = ⋂ i, ({x | Near (8*η) x (C.c i)}ᶜ ∩
      {x | Near (8*η) (-x) (C.c i)}ᶜ) := by ext; simp [away]
  rw [he]
  refine isOpen_iInter_of_finite fun i => IsOpen.inter ?_ ?_
  · rw [isOpen_compl_iff]
    simp only [Near, ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const
  · rw [isOpen_compl_iff]
    simp only [Near, ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const

theorem wall_subset_away {n : Space d} (hn : n ∈ B.D) (ho : Oblique n) :
    wall P n ⊆ C.away := by
  intro x hx i
  have ht : 8*η ≤ 12*η := by linarith [C.pos]
  constructor
  · intro h
    exact (C.strict i x (h.mono ht) _ hn (ho i).1).ne hx.2
  · intro h
    have hh := C.strict i (-x) (h.mono ht) _ (B.neg n hn)
      (fun he => (ho i).2 (by rw [← he,neg_neg]))
    rw [inner_neg_left,inner_neg_right,neg_neg,hx.2] at hh
    exact lt_irrefl _ hh

def enlarged (a : ℝ) : Set (Space d) :=
  {x | x ∈ thicken P (5*a) ∧ (x ∈ P ∨ C.testZone x ∨ x ∈ C.away)}

theorem subset_enlarged (ha : 0 ≤ a) : P ⊆ C.enlarged a :=
  fun _ hx => ⟨mem_thicken_self hx (by positivity),Or.inl hx⟩

theorem neg_enlarged (a : ℝ) : ∀ z ∈ C.enlarged a, -z ∈ C.enlarged a := by
  rintro z ⟨⟨p,hp,hz⟩,h⟩
  refine ⟨⟨-p,B.sym p hp,?_⟩,?_⟩
  · rw [neg_sub_neg,← neg_sub z p]
    exact cube0_neg hz
  rcases h with hp | ht | ho
  · exact Or.inl (B.sym z hp)
  · obtain ⟨i,hi⟩ := ht
    exact Or.inr (Or.inl ⟨i,by rw [neg_neg]; exact hi.symm⟩)
  · exact Or.inr (Or.inr fun i => by rw [neg_neg]; exact (ho i).symm)

end Centers
end RieszBases.Construction
