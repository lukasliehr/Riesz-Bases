module

public import RieszBases.Sufficiency.GraphSplit.Height
public import RieszBases.Sufficiency.Geometry.Counting
public import RieszBases.Sufficiency.Cuts.Boxes

@[expose] public section

/-!
# Comparing graph pieces with identical translated top planes

Inside a graph box the unique active normal decides membership in P.
If the tangential intervals and the translated plane agree, the
difference of two translated pieces is just the lower vertical strip
(with the side chosen according to the sign of the normal).
-/
open Set MeasureTheory Filter
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section
namespace RieszBases.Construction.Subdivision.Tile.Graph

open Criterion Relations Cuts

variable {N d : ℕ} {P : Set (Space d)} {B : Normal P} {T U : Tile d}
    (h : T.Graph B) (g : U.Graph B)

theorem height_between {x : Space d}
    (hx : ∀ i, i ≠ h.k → T.lo i ≤ x i ∧ x i ≤ T.hi i) :
    h.height x ∈ Ioo (T.lo h.k) (T.hi h.k) := by
  let y := WithLp.toLp 2 (fun i => if i = h.k then T.mid i else x i)
  have he (i) (hi : i ≠ h.k) : x i = y i := by simp [y,hi]
  rw [h.height_eq_of_same he]
  apply h.height_mem
  intro i
  by_cases hi : i = h.k
  · simpa [y,hi] using T.mid_mem h.k
  · rw [← he i hi]; exact hx i hi

theorem difference (t u : Space d) (hk : h.k = g.k) (hn : h.normal = g.normal)
    (ht : ⟪h.normal,t⟫ = ⟪h.normal,u⟫)
    (hb : ∀ i, i ≠ h.k → T.lo i + t i = U.lo i + u i ∧ T.hi i + t i = U.hi i + u i) :
    BoxStep (move t (P ∩ T.carrier) \ move u (P ∩ U.carrier)) := by
  let A := move t T.carrier
  have hA := boxStep_move t T.boxStep
  have ha (x : Space d) (hx : x-t ∈ T.carrier) (i : Fin d) (hi : i ≠ g.k) :
      U.lo i ≤ (x-u) i ∧ (x-u) i ≤ U.hi i := by
    have := hb i (by rwa [hk])
    have h' := hx i
    rw [PiLp.sub_apply] at h' ⊢
    constructor <;> linarith
  have he (x : Space d) :
      ⟪h.normal,x-t⟫ = 1 + ((x-u) g.k - g.height (x-u)) * g.normal g.k := by
    rw [← g.inner_eq,inner_sub_right,inner_sub_right,ht,hn]
  have aux (x : Space d) (hx : x-t ∈ T.carrier) :
      x ∈ move t (P ∩ T.carrier) \ move u (P ∩ U.carrier) ↔
      ⟪h.normal,x-t⟫ ≤ 1 ∧ ¬(U.lo g.k ≤ (x-u) g.k ∧ (x-u) g.k ≤ U.hi g.k) := by
    have hu : x-u ∈ U.carrier ↔ U.lo g.k ≤ (x-u) g.k ∧ (x-u) g.k ≤ U.hi g.k :=
      ⟨fun h => h _,fun h i => by
        by_cases hi : i = g.k
        · rwa [hi]
        exact ha _ hx i hi⟩
    rw [Set.mem_sdiff,mem_move,mem_move,Set.mem_inter_iff,Set.mem_inter_iff,h.mem_P hx,
      and_iff_left hx]
    by_cases h' : x-u ∈ U.carrier
    · have h₁ : ⟪h.normal,x-t⟫ = ⟪g.normal,x-u⟫ := by rw [he,g.inner_eq]
      rw [g.mem_P h',h₁,← hu]
      tauto
    · rw [← hu]; tauto
  have strip (x : Space d) (hx : x-t ∈ T.carrier) :
      x ∈ move t (P ∩ T.carrier) \ move u (P ∩ U.carrier) ↔
      if 0 < g.normal g.k then x g.k < U.lo g.k + u g.k else U.hi g.k + u g.k < x g.k := by
    have h' := g.height_between (ha _ hx)
    rw [aux _ hx,he,add_le_iff_nonpos_right,PiLp.sub_apply]
    have hn' := g.nz
    split
    · rename_i hpos
      have hu (z : ℝ) : z * g.normal g.k ≤ 0 ↔ z ≤ 0 := by
        constructor <;> intro hh <;> nlinarith
      rw [hu]
      constructor <;> rintro h
      · rcases h with ⟨h,h'⟩; push Not at h'; grind
      · rw [Set.mem_Ioo] at h'; grind
    · rename_i hneg
      have hu (z : ℝ) : z * g.normal g.k ≤ 0 ↔ 0 ≤ z := by
        have hn : g.normal g.k < 0 := lt_of_le_of_ne (not_lt.mp hneg) hn'
        constructor <;> intro hh <;> nlinarith
      rw [hu]
      constructor <;> rintro h
      · rcases h with ⟨h,h'⟩; push Not at h'; grind
      · rw [Set.mem_Ioo] at h'; grind
  have hsub : move t (P ∩ T.carrier) ⊆ A := Set.image_mono Set.inter_subset_right
  by_cases hpos : 0 < g.normal g.k
  · have eq : move t (P ∩ T.carrier) \ move u (P ∩ U.carrier) =
        A \ {x ∈ A | signed false (x g.k) ≤ -(U.lo g.k + u g.k)} := by
      ext x
      by_cases hx : x ∈ A
      · rw [strip _ (mem_move.mp hx)]
        simp [signed,hpos,hx]
      exact iff_of_false (fun h => hx (hsub h.1)) (fun h => hx h.1)
    rw [eq]
    exact hA.sdiff (hA.cut _ _ _)
  · have eq : move t (P ∩ T.carrier) \ move u (P ∩ U.carrier) =
        A \ {x ∈ A | signed true (x g.k) ≤ U.hi g.k + u g.k} := by
      ext x
      by_cases hx : x ∈ A
      · rw [strip _ (mem_move.mp hx)]
        simp [signed,hpos,hx]
      exact iff_of_false (fun h => hx (hsub h.1)) (fun h => hx h.1)
    rw [eq]
    exact hA.sdiff (hA.cut _ _ _)

theorem tcharge_eq (hN : 0 < N) (t u : Space d)
    (hk : h.k = g.k) (hn : h.normal = g.normal)
    (ht : ⟪h.normal,t⟫ = ⟪h.normal,u⟫)
    (hb : ∀ i, i ≠ h.k → T.lo i + t i = U.lo i + u i ∧ T.hi i + t i = U.hi i + u i) :
    tcharge N t (P ∩ T.carrier) = tcharge N u (P ∩ U.carrier) := by
  have aux (S T : Set (Space d)) (hb : Bornology.IsBounded S) (he : BoxStep (S \ T)) :
      tcharge N 0 S = tcharge N 0 (S ∩ T) := by
    have h := tcharge_sdiff hN 0 hb (inter_subset_left (s := S) (t := T))
    rw [Set.sdiff_self_inter,tcharge_boxStep hN _ he] at h
    exact sub_eq_zero.mp h.symm
  have ha := aux _ _ (bounded_move t (T.bounded.subset Set.inter_subset_right))
    (h.difference g t u hk hn ht hb)
  have hb' := aux _ _ (bounded_move u (U.bounded.subset Set.inter_subset_right))
    (g.difference h u t hk.symm hn.symm (by rw [← hn,ht])
      (fun i hi => by
        have h := hb i (by rwa [hk])
        exact ⟨h.1.symm,h.2.symm⟩))
  rw [Set.inter_comm (move t _) (move u _)] at ha
  have := ha.trans hb'.symm
  simpa only [tcharge_moved,zero_add] using this

end RieszBases.Construction.Subdivision.Tile.Graph
