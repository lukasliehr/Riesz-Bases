module

public import RieszBases.Sufficiency.Geometry.LocalCount
public import RieszBases.Sufficiency.Geometry.BoxCharge

@[expose] public section

/-!
# Crossing the walls of a finite translation family (Lemma 6.1)

From a regular point x the segments meeting a double wall have their
other endpoint in a finite union of proper affine hyperplanes. Joining
two generic points via a common intermediate point and using local
cancellation gives equality of the integer counts. This replaces the
distributional gradient argument.
-/

open Filter Topology Set Module MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Normal

open Criterion

variable {d : ℕ} {P V : Set (Space d)} {x y z u n m t : Space d}
  {T : Finset (Space d)} {B : Normal P}

/-- The linear functional vanishing on directions from x through a
double wall, written as a vector. -/
def blocker (x t n m : Space d) :=
  (⟪n,x+t⟫-1) • m - (⟪m,x+t⟫-1) • n

theorem blocker_ne (hnm : n ≠ m) (hx : ⟪n,x+t⟫ ≠ 1)
    (hn : ⟪n,z+t⟫ = 1) (hm : ⟪m,z+t⟫ = 1) : blocker x t n m ≠ 0 := by
  intro h
  have he := congrArg (fun w : Space d => ⟪w,z+t⟫) h
  simp only [blocker,inner_sub_left,real_inner_smul_left,hn,hm,mul_one,inner_zero_left] at he
  have he' : ⟪m,x+t⟫ - 1 = ⟪n,x+t⟫ - 1 := (sub_eq_zero.mp he).symm
  rw [blocker,he',← smul_sub] at h
  exact smul_ne_zero (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hnm.symm) h

theorem blocker_eq (hx : ⟪n,x+t⟫ ≠ 1) (hz : z ∈ segment ℝ x y)
    (hn : ⟪n,z+t⟫ = 1) (hm : ⟪m,z+t⟫ = 1) :
    ⟪blocker x t n m,y⟫ = ⟪blocker x t n m,x⟫ := by
  have hh : ⟪blocker x t n m,z+t⟫ = ⟪blocker x t n m,x+t⟫ := by
    simp only [blocker,inner_sub_left,real_inner_smul_left,hn,hm]
    ring
  rw [inner_add_right,inner_add_right,add_left_inj] at hh
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hz
  have hb' : b ≠ 0 := by
    intro he
    have ha' : a = 1 := by linarith
    exact hx (by simpa [he,ha'] using hn)
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right] at hh
  apply mul_left_cancel₀ hb'
  linear_combination hh - ⟪blocker x t n m,x⟫ * hab

/-- Genericity for every translated copy. -/
def Generic (B : Normal P) (T : Finset (Space d)) (x : Space d) :=
  ∀ t ∈ T, ∀ n ∈ B.D, ⟪n,x+t⟫ ≠ 1

theorem ae_generic (B : Normal P) (T : Finset (Space d)) :
    ∀ᵐ x ∂volume, B.Generic T x := by
  unfold Generic
  rw [eventually_all_finset]
  intro t _
  rw [eventually_all_finset]
  intro n hn
  exact (measurePreserving_add_right volume t).quasiMeasurePreserving.ae
    (ae_inner_ne (B.nonzero hn) 1)

theorem Generic.ae_segment (h : B.Generic T x) :
    ∀ᵐ y ∂volume, ∀ z ∈ segment ℝ x y, B.Good T z := by
  have hh : ∀ᵐ y ∂volume, ∀ t ∈ T, ∀ n ∈ B.D, ∀ m ∈ B.D, blocker x t n m ≠ 0 →
      ⟪blocker x t n m,y⟫ ≠ ⟪blocker x t n m,x⟫ := by
    rw [eventually_all_finset]; intro t _
    rw [eventually_all_finset]; intro n _
    rw [eventually_all_finset]; intro m _
    by_cases h0 : blocker x t n m = 0
    · exact ae_of_all _ fun _ he => (he h0).elim
    exact (ae_inner_ne h0 _).mono fun _ he _ => he
  filter_upwards [hh] with y hy z hz t ht n hn m hm he hf
  by_contra hne
  exact hy t ht n hn m hm (blocker_ne hne (h t ht n hn) he hf)
    (blocker_eq (h t ht n hn) hz he hf)

theorem ClosedOn.segment (h : B.ClosedOn T V) (hv : Convex ℝ V)
    (hx : x ∈ V) (hy : y ∈ V) (hg : ∀ z ∈ segment ℝ x y, B.Good T z) :
    total P T x = total P T y := by
  refine Relations.locally_constant_on (convex_segment (𝕜 := ℝ) x y).isPreconnected
    (total P T) ?_ (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  exact fun z hz => (h.local_total (hv.segment_subset hx hy hz) (hg z hz)).filter_mono
    nhdsWithin_le_nhds

theorem Generic.total_eq (hx : B.Generic T x) :
    total P T x = 2 * ∑ t ∈ T, P.indicator (fun _ => (1 : ℤ)) (x+t) := by
  classical
  rw [total,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  by_cases h : x+t ∈ P
  · have hi : x+t ∈ interior P := (B.interior_iff _).mpr fun n hn =>
      lt_of_le_of_ne ((B.mem _).mp h _ hn) (hx _ ht _ hn)
    norm_num [multiplicity,h,hi]
  · have hi : x+t ∉ interior P := fun e => h (interior_subset e)
    simp [multiplicity,h,hi]

theorem ClosedOn.count_constant (h : B.ClosedOn T V) (hv : Convex ℝ V) :
    ∃ k : ℤ, ∀ᵐ x ∂volume, x ∈ V →
      ∑ t ∈ T, P.indicator (fun _ => (1 : ℤ)) (x+t) = k := by
  by_cases h0 : volume V = 0
  · exact ⟨0,(ae_iff.mpr (measure_mono_null (fun x hx => by
      by_contra hn
      exact hx (fun h => (hn h).elim)) h0))⟩
  obtain ⟨x,hx,hgx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h0 (ae_restrict_of_ae (ae_generic B T))
  refine ⟨∑ t ∈ T, P.indicator (fun _ => (1 : ℤ)) (x+t),?_⟩
  filter_upwards [ae_generic B T] with y hgy hy
  obtain ⟨z,hz,hxz,hyz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h0
    (ae_restrict_of_ae (hgx.ae_segment.and hgy.ae_segment))
  have he := (h.segment hv hy hz hyz).trans (h.segment hv hx hz hxz).symm
  rw [hgx.total_eq,hgy.total_eq] at he
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) he

end RieszBases.Construction.Normal
