module

public import RieszBases.Sufficiency.Subdivision.Partition

@[expose] public section

/-!
# Congruent meshes of prescribed order

Subdivide each retained side into equal intervals of length in
[a, 2a]. The product of the original lengths controls the number
of cells after multiplying by the appropriate power of the mesh.
-/

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision

open Criterion Relations

variable {d : ℕ}

namespace Tile

def width (U : Tile d) (i : Fin d) : ℝ := U.hi i - U.lo i

theorem width_pos (U : Tile d) (i : Fin d) : 0 < U.width i := sub_pos.mpr (U.lt i)

def area (U : Tile d) (I : Finset (Fin d)) : ℝ := ∏ i ∈ I, U.width i

theorem area_pos (U : Tile d) (I : Finset (Fin d)) : 0 < U.area I :=
  Finset.prod_pos fun i _ => U.width_pos i

theorem width_half (U : Tile d) (i : Fin d) :
    U.mid i - U.lo i = U.width i / 2 ∧ U.hi i - U.mid i = U.width i / 2 := by
  simp only [Tile.mid,Tile.width]
  constructor <;> ring

end Tile

theorem interval_count {l a : ℝ} (ha : 0 < a) (hl : a ≤ l) :
    ∃ n : ℕ, 0 < n ∧ a ≤ l/n ∧ l/n ≤ 2*a := by
  have h : 1 ≤ l/a := (one_le_div ha).mpr hl
  have hp := Nat.floor_pos.mpr h
  have h' : (0 : ℝ) < ⌊l/a⌋₊ := by exact_mod_cast hp
  have hl' : 1 ≤ (⌊l/a⌋₊ : ℝ) := by exact_mod_cast hp
  refine ⟨_,hp,(le_div_iff₀ h').mpr ?_,(div_le_iff₀ h').mpr ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ ha).mp (Nat.floor_le (by linarith : 0 ≤ l/a))
  · have hh := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (l/a))
    nlinarith [mul_le_mul_of_nonneg_right hl' ha.le]

structure Mesh (U : Tile d) (I : Finset (Fin d)) (a : Fin d → ℝ) where
  count : Fin d → ℕ
  pos : ∀ i, 0 < count i
  off : ∀ i, i ∉ I → count i = 1
  lo : ∀ i ∈ I, a i ≤ U.width i / count i
  hi : ∀ i ∈ I, U.width i / count i ≤ 2*a i

theorem mesh_exists (U : Tile d) (I : Finset (Fin d)) (a : Fin d → ℝ)
    (ha : ∀ i, 0 < a i) (hl : ∀ i, a i ≤ U.width i) : Nonempty (Mesh U I a) := by
  choose n hn hn₁ hn₂ using fun i => interval_count (ha i) (hl i)
  exact ⟨⟨fun i => if i ∈ I then n i else 1,fun i => by split <;> simp [hn],
    fun i hi => by simp [hi],fun i hi => by simpa [hi] using hn₁ i,
    fun i hi => by simpa [hi] using hn₂ i⟩⟩

namespace Mesh

variable {U : Tile d} {I : Finset (Fin d)} {a : Fin d → ℝ} (q : Mesh U I a)

abbrev Key := ∀ i, Fin (q.count i)

def step (i : Fin d) := U.width i / q.count i

theorem step_pos (i : Fin d) : 0 < q.step i :=
  div_pos (U.width_pos i) (Nat.cast_pos.mpr (q.pos i))

theorem exact_width (i : Fin d) : (q.count i : ℝ) * q.step i = U.width i :=
  mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (q.pos i).ne')

def cell (j : q.Key) : Tile d where
  lo i := U.lo i + (j i).val * q.step i
  hi i := U.lo i + ((j i).val + 1 : ℝ) * q.step i
  lt i := by linarith [q.step_pos i]
  delta := U.delta

theorem cell_sub (j : q.Key) : (q.cell j).carrier ⊆ U.carrier := by
  apply Tile.sub_of_bounds
  intro i
  have hi : ((j i).val + 1 : ℝ) ≤ q.count i := by exact_mod_cast (j i).isLt
  have hh := (mul_le_mul_of_nonneg_right hi (q.step_pos i).le).trans_eq (q.exact_width i)
  simp only [cell]
  unfold Tile.width at hh
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (q.step_pos i).le)
  linarith

theorem cell_full (j : q.Key) : U.Full I (q.cell j) := by
  intro i hi
  have h : (j i).val < 1 := (j i).isLt.trans_eq (q.off _ hi)
  have he : (j i).val = 0 := by omega
  simp [cell,he,step,q.off _ hi,Tile.width]

theorem cell_width (j : q.Key) (i : Fin d) : (q.cell j).width i = q.step i := by
  unfold Tile.width cell
  simp only
  ring

theorem sep_coord {j l : q.Key} {i : Fin d} (h : j i < l i) :
    (q.cell j).hi i ≤ (q.cell l).lo i := by
  have he : ((j i).val + 1 : ℝ) ≤ (l i).val := by exact_mod_cast (show (j i).val+1 ≤ (l i).val from h)
  exact add_le_add_right (mul_le_mul_of_nonneg_right he (q.step_pos i).le) _

theorem sep {j l : q.Key} (h : j ≠ l) : Separated (q.cell j) (q.cell l) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine disjoint_left.mpr fun x hx hy => ?_
  have h₁ := ((q.cell j).interior_iff x).mp hx i
  have h₂ := ((q.cell l).interior_iff x).mp hy i
  rcases lt_or_gt_of_ne hi with h' | h'
  · exact (h₁.2.trans_le (q.sep_coord h')).not_ge h₂.1.le
  · exact (h₂.2.trans_le (q.sep_coord h')).not_ge h₁.1.le

theorem cover {x : Space d} (hx : x ∈ U.carrier) : ∃ j : q.Key, x ∈ (q.cell j).carrier := by
  have he (i : Fin d) : ∃ k : Fin (q.count i), U.lo i + k.val * q.step i ≤ x i ∧
      x i ≤ U.lo i + (k.val + 1 : ℝ) * q.step i := by
    let r := (x i - U.lo i) / q.step i
    have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr (hx _).1) (q.step_pos i).le
    have hu : r ≤ q.count i := (div_le_iff₀ (q.step_pos i)).mpr (by
      rw [q.exact_width,Tile.width]
      linarith [(hx i).2])
    have hpos := q.pos i
    let j := min ⌊r⌋₊ (q.count i - 1)
    have hlt : j < q.count i := by unfold j;omega
    have hj₁ : (j : ℝ) ≤ r := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hr)
    have hj₂ : r ≤ (j:ℝ) + 1 := by
      unfold j
      rcases le_total ⌊r⌋₊ (q.count i - 1) with he' | he'
      · rw [min_eq_left he']; exact (Nat.lt_floor_add_one r).le
      rw [min_eq_right he',Nat.cast_sub hpos,Nat.cast_one,sub_add_cancel]
      exact hu
    refine ⟨⟨j,hlt⟩,?_,?_⟩
    · exact (le_sub_iff_add_le'.mp ((le_div_iff₀ (q.step_pos i)).mp hj₁))
    · exact sub_le_iff_le_add'.mp ((div_le_iff₀ (q.step_pos i)).mp hj₂)
  choose j hj using he
  exact ⟨j,fun i => hj i⟩

theorem card_bound {h : ℝ} (hh : 0 ≤ h) (ha : ∀ i ∈ I, h ≤ a i) :
    (Fintype.card q.Key : ℝ) * h ^ I.card ≤ U.area I := by
  have he : Fintype.card q.Key = ∏ i ∈ I, q.count i := by
    unfold Key
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact (Finset.prod_subset (Finset.subset_univ I) (fun i _ hi => q.off i hi)).symm
  rw [he,Nat.cast_prod,← Finset.prod_const,← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (by positivity) hh) fun i hi =>
    (le_div_iff₀' (Nat.cast_pos.mpr (q.pos i))).mp ((ha i hi).trans (q.lo i hi))

end Mesh

end RieszBases.Construction.Subdivision
