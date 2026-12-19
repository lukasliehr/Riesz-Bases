module

public import RieszBases.Sufficiency.Geometry.Centers

@[expose] public section

/-!
# Finite facet translation orbits (Lemma 6.1, Step 1)

Two points have the same incident facets iff they lie in the same open
face. Instead of constructing the face lattice, we show that a step on
one point transports all points with its incidence pattern to points of
a single pattern. A path between two distinct points with the same pattern
could then be iterated, contradicting boundedness.
-/

open Filter Topology Set Module Relation
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction

open Criterion

variable {d : ℕ} {P : Set (Space d)} {x y z u s : Space d}

def Pairing (P : Set (Space d)) (u s : Space d) : Prop :=
  ∀ x, x ∈ wall P u ↔ x + s ∈ wall P (-u)

theorem Pairing.reverse (h : Pairing P u s) : Pairing P (-u) (-s) := by
  intro x
  simpa only [neg_neg,neg_add_cancel_right] using (h (x + -s)).symm

namespace Normal

variable (B : Normal P)

include B in
theorem wall_neg {u : Space d} {x : Space d} (h : x ∈ wall P u) : -x ∈ wall P (-u) :=
  ⟨B.sym x h.1,by rw [inner_neg_left,inner_neg_right,neg_neg,h.2]⟩

theorem pairing_exists (hu : u ∈ B.D) : ∃ s, Pairing P u s := by
  obtain ⟨c,hc⟩ := B.paired u hu
  refine ⟨-(2 • c),fun x => ?_⟩
  constructor
  · intro hx
    have h := B.wall_neg (hc x hx)
    rwa [show x + -(2 • c) = -(2 • c - x) by abel]
  · intro hx
    have hh := B.wall_neg hx
    rw [neg_neg] at hh
    have h := hc _ hh
    rwa [show 2 • c - -(x + -(2 • c)) = x by abel] at h

/-- A step along an incident facet to its opposite. -/
def Adjacent (x y : Space d) : Prop :=
  ∃ u ∈ B.D, ∃ s, Pairing P u s ∧ x ∈ wall P u ∧ y = x + s

def orbit (x : Space d) := {y | ReflTransGen B.Adjacent x y}

variable {B}

theorem Adjacent.target (h : B.Adjacent x y) : y ∈ P := by
  obtain ⟨u,_,s,hs,hx,rfl⟩ := h
  exact ((hs x).mp hx).1

theorem Adjacent.rev (h : B.Adjacent x y) : B.Adjacent y x := by
  obtain ⟨u,hu,s,hs,hx,rfl⟩ := h
  exact ⟨-u,B.neg _ hu,-s,hs.reverse,(hs x).mp hx,by abel⟩

theorem Adjacent.neg (h : B.Adjacent x y) : B.Adjacent (-x) (-y) := by
  obtain ⟨u,hu,s,hs,hx,rfl⟩ := h
  exact ⟨-u,B.neg _ hu,-s,hs.reverse,B.wall_neg hx,by abel⟩

theorem orbit_self (B : Normal P) (x : Space d) : x ∈ B.orbit x := ReflTransGen.refl

theorem orbit_step (h : y ∈ B.orbit x) (h' : B.Adjacent y z) : z ∈ B.orbit x :=
  ReflTransGen.tail h h'

theorem orbit_trans (h : y ∈ B.orbit x) (h' : z ∈ B.orbit y) : z ∈ B.orbit x :=
  ReflTransGen.trans h h'

theorem orbit_rev (h : y ∈ B.orbit x) : x ∈ B.orbit y := by
  change ReflTransGen _ _ _ at h ⊢
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ h ih => exact ReflTransGen.head h.rev ih

theorem orbit_neg (h : y ∈ B.orbit x) : -y ∈ B.orbit (-x) := by
  change ReflTransGen _ _ _ at h ⊢
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ h ih => exact ih.tail h.neg

theorem orbit_subset (B : Normal P) (hx : x ∈ P) : B.orbit x ⊆ P := by
  intro y h
  rcases ReflTransGen.cases_tail h with rfl | ⟨_,_,h⟩
  · exact hx
  · exact h.target

variable (B)

def active (x : Space d) := B.D.filter fun n => ⟪n,x⟫ = 1

theorem active_iff (x u : Space d) : u ∈ B.active x ↔ u ∈ B.D ∧ ⟪u,x⟫ = 1 :=
  Finset.mem_filter

/-- One-sided extension beyond x for two points in the same open face. -/
theorem extend_beyond (hx : x ∈ P) (he : B.active x = B.active y) :
    ∃ t : ℝ, 0 < t ∧ x + t • (x-y) ∈ P := by
  have hh : ∀ᶠ t : ℝ in 𝓝 0, ∀ n ∈ B.D, ⟪n,x + t • (x-y)⟫ ≤ 1 := by
    rw [eventually_all_finset]
    intro n hn
    rcases ((B.mem _).mp hx _ hn).eq_or_lt with h | h
    · have h' := (B.active_iff y n).mp (he ▸ (B.active_iff x n).mpr ⟨hn,h⟩)
      exact Eventually.of_forall fun t => by
        rw [inner_add_right,real_inner_smul_right,inner_sub_right,h,h'.2]
        linarith
    · have hc : Continuous (fun t : ℝ => ⟪n,x + t • (x-y)⟫) := by fun_prop
      exact (hc.continuousAt.eventually_lt continuousAt_const (by simpa using h)).mono
        fun _ h => h.le
  obtain ⟨t,ht,ht0⟩ := ((hh.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (a := 0) (s := Ioi (0 : ℝ)))).exists
  exact ⟨t,ht0,(B.mem _).mpr ht⟩

private theorem active_move_le (_hu : u ∈ B.D) (hs : Pairing P u s)
    (hx : x ∈ wall P u) (hy : y ∈ wall P u) (he : B.active x = B.active y) :
    B.active (x+s) ⊆ B.active (y+s) := by
  obtain ⟨t,ht,hp⟩ := B.extend_beyond hx.1 he
  have hw : x + t • (x-y) ∈ wall P u := by
    refine ⟨hp,?_⟩
    rw [inner_add_right,real_inner_smul_right,inner_sub_right,hx.2,hy.2]
    ring
  intro n hn
  obtain ⟨hnd,hne⟩ := (B.active_iff _ _).mp hn
  have h1 := (B.mem _).mp ((hs _).mp hw).1 n hnd
  have h2 := (B.mem _).mp ((hs _).mp hy).1 n hnd
  rw [show x + t • (x-y) + s = (x+s) + t • ((x+s) - (y+s)) by
    rw [add_sub_add_right_eq_sub]; abel] at h1
  rw [inner_add_right,hne,real_inner_smul_right,inner_sub_right,hne] at h1
  apply (B.active_iff _ _).mpr
  exact ⟨hnd,le_antisymm h2 (by nlinarith)⟩

theorem transport_step (ha : B.Adjacent x y) (hz : z ∈ P) (he : B.active x = B.active z) :
    z + (y-x) ∈ P ∧ B.active y = B.active (z + (y-x)) := by
  obtain ⟨u,hu,s,hs,hx,rfl⟩ := ha
  have hzu : z ∈ wall P u :=
    ⟨hz, ((B.active_iff z u).mp (he ▸ (B.active_iff x u).mpr ⟨hu,hx.2⟩)).2⟩
  rw [add_sub_cancel_left]
  exact ⟨((hs _).mp hzu).1,Finset.Subset.antisymm
    (B.active_move_le hu hs hx hzu he) (B.active_move_le hu hs hzu hx he.symm)⟩

theorem transport (ha : y ∈ B.orbit x) (hz : z ∈ P) (he : B.active x = B.active z) :
    z + (y-x) ∈ P ∧ B.active y = B.active (z + (y-x)) := by
  change ReflTransGen B.Adjacent x y at ha
  induction ha with
  | refl => simpa using And.intro hz he
  | tail _ h ih =>
    have hh := B.transport_step h ih.1 ih.2
    rwa [add_assoc,sub_add_sub_cancel'] at hh

/-- A cycle in incidence patterns has zero translation. -/
theorem orbit_unique (hx : x ∈ P) (hy : y ∈ B.orbit x) (he : B.active x = B.active y) :
    x = y := by
  have hh : ∀ n : ℕ, x + (n : ℝ) • (y-x) ∈ P ∧
      B.active x = B.active (x + (n : ℝ) • (y-x)) := by
    intro n
    induction n with
    | zero => simp [hx]
    | succ n ih =>
      rw [Nat.cast_succ,add_smul,one_smul,← add_assoc]
      have h := B.transport hy ih.1 ih.2
      exact ⟨h.1,he.trans h.2⟩
  ext i
  have hb (n : ℕ) := B.outer (hh n).1 i
  simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul] at hb
  by_contra hn
  have hp := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn))
  obtain ⟨n,hN⟩ := exists_nat_gt ((1 + |x i|) / |y i - x i|)
  have ht := (div_lt_iff₀ hp).mp hN
  have h₁ := abs_sub_le (x i + n * (y i - x i)) 0 (x i)
  rw [add_sub_cancel_left,sub_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)] at h₁
  linarith [hb n]

theorem finite_orbit (hx : x ∈ P) : (B.orbit x).Finite := by
  apply Set.Finite.of_injOn (f := B.active) _ _ B.D.powerset.finite_toSet
  · exact fun z _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  · intro y hy z hz he
    exact B.orbit_unique (B.orbit_subset hx hy) (orbit_trans (orbit_rev hy) hz) he

end Normal
end RieszBases.Construction
