module

public import RieszBases.Sufficiency.Subdivision.Partition

@[expose] public section

/-!
# Concatenation of the two box lists

The low-dimensional boxes are kept in nesting order. For concatenation
one first chooses the left list and only then bounds the diameter of all
new boxes on the right, using the full interior of each earlier piece.
-/

open Filter Topology MeasureTheory Set Metric
open scoped InnerProductSpace RealInnerProductSpace Pointwise

noncomputable section

namespace RieszBases.Construction.Subdivision

open Criterion Relations

variable {d : ℕ} {P : Set (Space d)} {B : Normal P}

theorem Separated.symm {X Y : Tile d} (h : Separated X Y) : Separated Y X := Disjoint.symm h

structure Batch (d : ℕ) where
  low : List (Tile d)
  high : List (Tile d)

namespace Batch

def empty (d : ℕ) : Batch d := ⟨[],[]⟩
def append (u v : Batch d) : Batch d := ⟨u.low ++ v.low,u.high ++ v.high⟩
def all (u : Batch d) := u.low ++ u.high
def budget (u : Batch d) := (u.low.map Tile.size).sum
def total (P : Set (Space d)) (N : ℕ) (u : Batch d) := (u.all.map (Tile.cost P N)).sum

def Within (u : Batch d) (r : ℝ) : Prop := ∀ U ∈ u.all, diam U.carrier < r

def Apart (u v : Batch d) : Prop := ∀ U ∈ u.all, ∀ V ∈ v.all, Separated U V

def Symmetric (u : Batch d) : Prop :=
  ∀ U ∈ u.all, ∀ V ∈ u.all, Disjoint (interior U.carrier) (interior (-V.carrier))

structure Valid (B : Normal P) (u : Batch d) : Prop where
  sep : u.all.Pairwise Separated
  inside : ∀ U ∈ u.low, (interior (P ∩ U.carrier)).Nonempty
  hits : ∀ U ∈ u.low, U.Hits B
  chain : u.low.IsChain (Tile.Nests P)
  graph : ∀ V ∈ u.high, Nonempty (V.Graph B)

variable {u v : Batch d}

theorem empty_valid (B : Normal P) : Valid B (empty d) := by
  constructor <;> simp [empty,all]

theorem empty_within (r : ℝ) : (empty d).Within r := by simp [Within,empty,all]

theorem mem_append {X : Tile d} : X ∈ (u.append v).all ↔ X ∈ u.all ∨ X ∈ v.all := by
  simp only [all,append,List.mem_append]
  tauto

theorem budget_append : (u.append v).budget = u.budget + v.budget := by
  simp [budget,append]

theorem total_append (P : Set (Space d)) (N : ℕ) :
    (u.append v).total P N = u.total P N + v.total P N := by
  simp only [total,append,all,List.map_append,List.sum_append]; abel

theorem Within.append {r : ℝ} (hu : u.Within r) (hv : v.Within r) :
    (u.append v).Within r := by
  intro X hx
  exact (mem_append.mp hx).elim (hu X) (hv X)

theorem Within.mono {r s : ℝ} (hu : u.Within r) (hrs : r ≤ s) : u.Within s :=
  fun _ hx => (hu _ hx).trans_le hrs

theorem Valid.cap (hu : Valid B u) {r : ℝ} (hr : 0 < r) :
    ∃ r', 0 < r' ∧ r' ≤ r ∧
      ∀ V : Tile d, diam V.carrier < r' → ∀ U ∈ u.low, U.Nests P V := by
  classical
  have he : ∀ᶠ a : ℝ in 𝓝[>] 0,
      ∀ U ∈ u.low.toFinset, ∀ V : Tile d, diam V.carrier < a → U.Nests P V := by
    rw [eventually_all_finset]
    intro U hU
    obtain ⟨s,hs,h⟩ := U.nests_small (hu.inside U (List.mem_toFinset.mp hU))
    filter_upwards [(gt_mem_nhds hs).filter_mono nhdsWithin_le_nhds] with a ha V hV
    exact h V (hV.trans ha)
  obtain ⟨a,ha,ha',h₀⟩ := (he.and (((gt_mem_nhds hr).filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (a := 0) (s := Ioi (0 : ℝ))))).exists
  exact ⟨a,h₀,ha'.le,fun V hV U hU => ha U (List.mem_toFinset.mpr hU) V hV⟩

theorem Valid.append (hu : Valid B u) (hv : Valid B v) (hs : u.Apart v)
    (hn : ∀ V ∈ v.low, ∀ U ∈ u.low, U.Nests P V) : Valid B (u.append v) := by
  obtain ⟨hl,hh,hc⟩ := List.pairwise_append.mp hu.sep
  obtain ⟨hl',hh',hc'⟩ := List.pairwise_append.mp hv.sep
  have hll : ∀ U ∈ u.low, ∀ V ∈ v.low, Separated U V := fun U hu V hv =>
    hs U (List.mem_append_left _ hu) V (List.mem_append_left _ hv)
  have hhh : ∀ U ∈ u.high, ∀ V ∈ v.high, Separated U V := fun U hu V hv =>
    hs U (List.mem_append_right _ hu) V (List.mem_append_right _ hv)
  refine ⟨List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨hl,hl',hll⟩,
    List.pairwise_append.mpr ⟨hh,hh',hhh⟩,?_⟩,?_,?_,?_,?_⟩
  · intro U hU V hV
    rcases List.mem_append.mp hU with h₁ | h₁ <;> rcases List.mem_append.mp hV with h₂ | h₂
    · exact hc U h₁ V h₂
    · exact hs U (List.mem_append_left _ h₁) V (List.mem_append_right _ h₂)
    · exact (hs V (List.mem_append_right _ h₂) U (List.mem_append_left _ h₁)).symm
    · exact hc' U h₁ V h₂
  · exact fun X hx => (List.mem_append.mp hx).elim (hu.inside X) (hv.inside X)
  · exact fun X hx => (List.mem_append.mp hx).elim (hu.hits X) (hv.hits X)
  · exact hu.chain.append hv.chain fun X hx Y hy =>
      hn Y (List.mem_of_mem_head? hy) X (List.mem_of_mem_getLast? hx)
  · exact fun X hx => (List.mem_append.mp hx).elim (hu.graph X) (hv.graph X)

end Batch

end RieszBases.Construction.Subdivision
