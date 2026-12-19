module

public import RieszBases.Sufficiency.Geometry.Orbits

@[expose] public section

/-!
# Incidence and local cancellation on a wall

Interior points count twice and boundary points once. At a point with
a unique active constraint this convention makes a translated pair of
indicators sum to two throughout a neighborhood, including the wall.
-/

open Filter Topology Set Module
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction

open Criterion

variable {d : ℕ} {P : Set (Space d)} {x y u s t : Space d}

namespace Normal

variable (B : Normal P)

theorem nonzero (hu : u ∈ B.D) : u ≠ 0 := by
  obtain ⟨x,hx,_⟩ := B.clean u hu
  intro he
  rw [he,inner_zero_left] at hx
  exact zero_ne_one hx

theorem interior_iff (z : Space d) :
    z ∈ interior P ↔ ∀ n ∈ B.D, ⟪n,z⟫ < 1 := by
  refine ⟨fun hz n hn => ?_, B.interior_of_strict⟩
  have hc : Continuous (fun t : ℝ => z + t • n) := by fun_prop
  have ht := hc.tendsto 0
  rw [zero_smul,add_zero] at ht
  have h := ht.eventually (mem_interior_iff_mem_nhds.mp hz)
  obtain ⟨r,hr,hr0⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (a := 0) (s := Ioi (0 : ℝ)))).exists
  have hh := (B.mem _).mp hr n hn
  change ⟪n,z + r • n⟫ ≤ 1 at hh
  rw [inner_add_right,real_inner_smul_right] at hh
  linarith [mul_pos (show 0 < r from hr0) (real_inner_self_pos.mpr (B.nonzero hn))]

theorem exists_wall (hx : x ∈ P) (hh : x ∉ interior P) :
    ∃ n ∈ B.D, x ∈ wall P n := by
  rw [B.interior_iff] at hh
  push Not at hh
  obtain ⟨n,hn,h⟩ := hh
  exact ⟨n,hn,hx,le_antisymm ((B.mem x).mp hx _ hn) h⟩

theorem pairing_unique (hu : u ∈ B.D) (hs : Pairing P u s) (ht : Pairing P u t) : s = t := by
  obtain ⟨x,hx,hclean⟩ := B.clean _ hu
  have hxw : x ∈ wall P u := ⟨(B.clean_iff hu hclean).self_of_nhds.mpr hx.le,hx⟩
  have hstep (y : Space d) (hy : y ∈ wall P u) : y + (s-t) ∈ wall P u := by
    have hh := (ht.reverse _).mp ((hs _).mp hy)
    rwa [neg_neg,add_assoc, ← sub_eq_add_neg] at hh
  have hh (n : ℕ) : x + (n : ℝ) • (s-t) ∈ wall P u := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [Nat.cast_succ,add_smul,one_smul,← add_assoc]
      exact hstep _ ih
  ext i
  by_contra hn
  have hp := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨n,hN⟩ := exists_nat_gt ((1 + |x i|) / |s i - t i|)
  have ht := (div_lt_iff₀ hp).mp hN
  have hb := B.outer (hh n).1 i
  simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul] at hb
  have h₁ := abs_sub_le (x i + n * (s i - t i)) 0 (x i)
  rw [add_sub_cancel_left,sub_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)] at h₁
  linarith

open scoped Classical in
def jump (u : Space d) : Space d := if hu : u ∈ B.D then (B.pairing_exists hu).choose else 0

theorem jump_spec (hu : u ∈ B.D) : Pairing P u (B.jump u) := by
  rw [jump,dite_eq_left hu]
  exact (B.pairing_exists hu).choose_spec

theorem jump_neg (hu : u ∈ B.D) : B.jump (-u) = -B.jump u :=
  B.pairing_unique (B.neg _ hu) (B.jump_spec (B.neg _ hu)) (B.jump_spec hu).reverse

theorem jump_value (hu : u ∈ B.D) : ⟪u,B.jump u⟫ = -2 := by
  obtain ⟨x,hx,hclean⟩ := B.clean _ hu
  have hxw : x ∈ wall P u := ⟨(B.clean_iff hu hclean).self_of_nhds.mpr hx.le,hx⟩
  have h := ((B.jump_spec hu x).mp hxw).2
  rw [inner_neg_left,inner_add_right,hx] at h
  linarith

/-- At most one supporting plane through the point. No membership in P is required. -/
def Regular (z : Space d) : Prop :=
  ∀ n ∈ B.D, ∀ m ∈ B.D, ⟪n,z⟫ = 1 → ⟪m,z⟫ = 1 → n = m

open scoped Classical in
def multiplicity (P : Set (Space d)) (x : Space d) : ℤ :=
  (if x ∈ P then 1 else 0) + (if x ∈ interior P then 1 else 0)

theorem local_chart (hu : u ∈ B.D) (hx : x ∈ wall P u) (hr : B.Regular x) :
    ∀ᶠ z in 𝓝 x, (z ∈ P ↔ ⟪u,z⟫ ≤ 1) ∧ (z ∈ interior P ↔ ⟪u,z⟫ < 1) := by
  classical
  have hs : ∀ w ∈ B.D.erase u, ⟪w,x⟫ < 1 := by
    intro w hw
    obtain ⟨hne,hw'⟩ := Finset.mem_erase.mp hw
    exact lt_of_le_of_ne ((B.mem _).mp hx.1 _ hw') (fun he => hne (hr w hw' u hu he hx.2))
  filter_upwards [Faceted.eventually_strict hs] with z hz
  have h' : ∀ w ∈ B.D, w ≠ u → ⟪w,z⟫ < 1 := fun w hw he =>
    hz _ (Finset.mem_erase.mpr ⟨he,hw⟩)
  refine ⟨(B.clean_iff hu h').self_of_nhds, ?_⟩
  rw [B.interior_iff]
  exact ⟨fun h => h _ hu, fun h w hw => by
    rcases eq_or_ne w u with rfl | he
    · exact h
    · exact h' w hw he⟩

theorem local_cancel (hu : u ∈ B.D) (hx : x ∈ wall P u)
    (hr : B.Regular x) (hr' : B.Regular (x + B.jump u)) :
    ∀ᶠ z in 𝓝 x, multiplicity P z + multiplicity P (z + B.jump u) = 2 := by
  have ht := B.local_chart (B.neg _ hu) ((B.jump_spec hu x).mp hx) hr'
  have hc : Continuous fun z : Space d => z + B.jump u := by fun_prop
  filter_upwards [B.local_chart hu hx hr,(hc.tendsto x).eventually ht] with z hz hz'
  have he : ⟪-u,z+B.jump u⟫ = 2 - ⟪u,z⟫ := by
    rw [inner_neg_left,inner_add_right,B.jump_value hu]
    ring
  simp only [multiplicity,hz.1,hz.2,hz'.1,hz'.2,he]
  split_ifs <;> first | norm_num | linarith
  all_goals exfalso; linarith

end Normal
end RieszBases.Construction
