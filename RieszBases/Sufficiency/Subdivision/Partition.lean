module

public import RieszBases.Sufficiency.Subdivision.Lift

@[expose] public section

/-!
# Finite grids cut by old box sides

Only retained coordinates are cut. The remaining sides of each cell
stay equal to the sides of the parent box.
-/

open Filter Topology MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision

open Criterion Relations

variable {d : ℕ}

namespace Tile

variable {S T : Tile d}

theorem sub_of_bounds (h : ∀ i, T.lo i ≤ S.lo i ∧ S.hi i ≤ T.hi i) :
    S.carrier ⊆ T.carrier := by
  intro x hx i
  exact ⟨(h i).1.trans (hx i).1,(hx i).2.trans (h i).2⟩

theorem bounds_of_sub (h : S.carrier ⊆ T.carrier) (i : Fin d) :
    T.lo i ≤ S.lo i ∧ S.hi i ≤ T.hi i := by
  have hl : WithLp.toLp 2 S.lo ∈ S.carrier := fun j => ⟨le_rfl,(S.lt j).le⟩
  have hu : WithLp.toLp 2 S.hi ∈ S.carrier := fun j => ⟨(S.lt j).le,le_rfl⟩
  exact ⟨(h hl i).1,(h hu i).2⟩

def Aligned (T : Tile d) (p : Fin d × ℝ) : Prop := T.hi p.1 ≤ p.2 ∨ p.2 ≤ T.lo p.1

theorem Aligned.mono {p : Fin d × ℝ} (h : T.Aligned p) (hs : S.carrier ⊆ T.carrier) :
    S.Aligned p :=
  h.imp ((bounds_of_sub hs p.1).2.trans ·) (·.trans (bounds_of_sub hs p.1).1)

def Full (T : Tile d) (I : Finset (Fin d)) (U : Tile d) :=
  ∀ i, i ∉ I → U.lo i = T.lo i ∧ U.hi i = T.hi i

theorem Full.trans {I : Finset (Fin d)} {U : Tile d} (h : T.Full I S) (h' : S.Full I U) :
    T.Full I U := fun i hi =>
  ⟨(h' i hi).1.trans (h i hi).1,(h' i hi).2.trans (h i hi).2⟩

def firstHalf (T : Tile d) (i : Fin d) (a : ℝ) (h : T.lo i < a) : Tile d where
  lo := T.lo
  hi := Function.update T.hi i a
  lt j := by
    by_cases hj : j = i
    · subst j; simpa
    · simpa [hj] using T.lt j
  delta := T.delta

def lastHalf (T : Tile d) (i : Fin d) (a : ℝ) (h : a < T.hi i) : Tile d where
  lo := Function.update T.lo i a
  hi := T.hi
  lt j := by
    by_cases hj : j = i
    · subst j; simpa
    · simpa [hj] using T.lt j
  delta := T.delta

theorem mem_first (T : Tile d) (i : Fin d) (a : ℝ) (hl : T.lo i < a) (hu : a < T.hi i)
    (x : Space d) :
    x ∈ (T.firstHalf i a hl).carrier ↔ x ∈ T.carrier ∧ x i ≤ a := by
  have he (j) (h : j ≠ i) : (T.firstHalf i a hl).hi j = T.hi j := by simp [firstHalf,h]
  have hi : (T.firstHalf i a hl).hi i = a := by simp [firstHalf]
  constructor
  · intro hx
    have hh := (hx i).2.trans_eq hi
    refine ⟨fun j => ⟨(hx j).1,?_⟩,hh⟩
    by_cases hj : j = i
    · subst j; exact hh.trans hu.le
    exact (hx j).2.trans_eq (he j hj)
  · rintro ⟨hx,hh⟩ j
    refine ⟨(hx j).1,?_⟩
    by_cases hj : j = i
    · subst j; rwa [hi]
    rw [he j hj]; exact (hx j).2

theorem mem_last (T : Tile d) (i : Fin d) (a : ℝ) (hl : T.lo i < a) (hu : a < T.hi i)
    (x : Space d) :
    x ∈ (T.lastHalf i a hu).carrier ↔ x ∈ T.carrier ∧ a ≤ x i := by
  have he (j) (h : j ≠ i) : (T.lastHalf i a hu).lo j = T.lo j := by simp [lastHalf,h]
  have hi : (T.lastHalf i a hu).lo i = a := by simp [lastHalf]
  constructor
  · intro hx
    have hh : a ≤ x i := hi ▸ (hx i).1
    refine ⟨fun j => ⟨?_,(hx j).2⟩,hh⟩
    by_cases hj : j = i
    · subst j; exact hl.le.trans hh
    exact (he j hj) ▸ (hx j).1
  · rintro ⟨hx,hh⟩ j
    refine ⟨?_,(hx j).2⟩
    by_cases hj : j = i
    · subst j; rwa [hi]
    rw [he j hj]; exact (hx j).1

end Tile

def Separated (S T : Tile d) : Prop := Disjoint (interior S.carrier) (interior T.carrier)

theorem Separated.sub {S T U V : Tile d} (h : Separated S T) (hu : U.carrier ⊆ S.carrier)
    (hv : V.carrier ⊆ T.carrier) : Separated U V :=
  h.mono (interior_mono hu) (interior_mono hv)

theorem Separated.ne {S T : Tile d} (h : Separated S T) : S ≠ T := by
  rintro rfl
  exact disjoint_left.mp h S.mid_interior S.mid_interior

structure Grid (T : Tile d) (I : Finset (Fin d)) (C : Finset (Tile d)) : Prop where
  sub : ∀ U ∈ C, U.carrier ⊆ T.carrier
  full : ∀ U ∈ C, T.Full I U
  cover : ∀ x ∈ T.carrier, ∃ U ∈ C, x ∈ U.carrier
  sep : ∀ U ∈ C, ∀ V ∈ C, U ≠ V → Separated U V

open Classical in
theorem grid_exists (I : Finset (Fin d)) (s : Finset (Fin d × ℝ)) (hs : ∀ p ∈ s, p.1 ∈ I)
    (T : Tile d) :
    ∃ C : Finset (Tile d), Grid T I C ∧ ∀ U ∈ C, ∀ p ∈ s, U.Aligned p := by
  classical
  induction s using Finset.induction_on generalizing T with
  | empty =>
    refine ⟨{T},⟨?_,?_,?_,?_⟩,?_⟩
    · simp
    · simp [Tile.Full]
    · exact fun x hx => ⟨T,Finset.mem_singleton_self _,hx⟩
    · simp
    · simp
  | @insert p s _ ih =>
    obtain ⟨i,a⟩ := p
    have hi : i ∈ I := hs (i,a) (Finset.mem_insert_self _ _)
    have hs' : ∀ p ∈ s, p.1 ∈ I := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    by_cases ha : T.Aligned (i,a)
    · obtain ⟨C,hC,h⟩ := ih hs' T
      refine ⟨C,hC,fun U hU p hp => ?_⟩
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact ha.mono (hC.sub U hU)
      exact h U hU _ hp
    change ¬ (T.hi i ≤ a ∨ a ≤ T.lo i) at ha
    obtain ⟨hu,hl⟩ := not_or.mp ha
    let L := T.firstHalf i a (not_le.mp hl)
    let R := T.lastHalf i a (not_le.mp hu)
    have hL (x) : x ∈ L.carrier ↔ x ∈ T.carrier ∧ x i ≤ a :=
      T.mem_first i a (not_le.mp hl) (not_le.mp hu) x
    have hR (x) : x ∈ R.carrier ↔ x ∈ T.carrier ∧ a ≤ x i :=
      T.mem_last i a (not_le.mp hl) (not_le.mp hu) x
    have hlo : L.hi i = a := by simp [L,Tile.firstHalf]
    have hro : R.lo i = a := by simp [R,Tile.lastHalf]
    have hsep : Separated L R := disjoint_left.mpr fun x hx hy =>
      ((L.interior_iff x |>.mp hx i).2).not_ge
        (by rw [hlo,← hro]; exact ((R.interior_iff _).mp hy i).1.le)
    obtain ⟨C,hC,hc⟩ := ih hs' L
    obtain ⟨D,hD,hd⟩ := ih hs' R
    refine ⟨C ∪ D,⟨?_,?_,?_,?_⟩,?_⟩
    · intro U hU x hx
      rcases Finset.mem_union.mp hU with h | h
      · exact ((hL x).mp (hC.sub U h hx)).1
      · exact ((hR x).mp (hD.sub U h hx)).1
    · intro U hU j hj
      have hji : j ≠ i := fun h => hj (h.symm ▸ hi)
      rcases Finset.mem_union.mp hU with h | h
      · simpa [L,Tile.firstHalf,hji] using hC.full U h j hj
      · simpa [R,Tile.lastHalf,hji] using hD.full U h j hj
    · intro x hx
      rcases le_total (x i) a with h | h
      · obtain ⟨U,hU,hu⟩ := hC.cover x ((hL x).mpr ⟨hx,h⟩)
        exact ⟨U,Finset.mem_union_left _ hU,hu⟩
      · obtain ⟨U,hU,hu⟩ := hD.cover x ((hR x).mpr ⟨hx,h⟩)
        exact ⟨U,Finset.mem_union_right _ hU,hu⟩
    · intro U hU V hV hne
      rcases Finset.mem_union.mp hU with hx | hx <;>
        rcases Finset.mem_union.mp hV with hy | hy
      · exact hC.sep _ hx _ hy hne
      · exact hsep.sub (hC.sub _ hx) (hD.sub _ hy)
      · exact Disjoint.symm (hsep.sub (hC.sub _ hy) (hD.sub _ hx))
      · exact hD.sep _ hx _ hy hne
    · intro U hU p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · rcases Finset.mem_union.mp hU with h | h
        · exact Or.inl ((Tile.bounds_of_sub (hC.sub _ h) i).2.trans_eq hlo)
        · exact Or.inr (hro ▸ (Tile.bounds_of_sub (hD.sub _ h) i).1)
      rcases Finset.mem_union.mp hU with h | h
      · exact hc U h p hp
      · exact hd U h p hp

end RieszBases.Construction.Subdivision
