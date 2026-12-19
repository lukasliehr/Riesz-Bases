module

public import RieszBases.Sufficiency.GraphRun.Single
public import RieszBases.Sufficiency.GraphRun.Law

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.GraphRun

open Criterion Relations Cuts Subdivision

variable {d n N K : ℕ} {a b c δ ε η r L : ℝ} {P : Set (Space d)} {B : Normal P}
    {C : Centers B η} {T : Tile d}

/-! Process the graph boxes in any order. Allocate half the remaining
error to the next reset and half to the tail. The terminal reset ensures
that the final remainder is a rectangular step set. -/

variable {ρ R : ℝ} (D : Decomposition B ρ)

theorem terminal (hc : 0 < c) (hr : 0 < r) (hR : 0 < R) : GRun D C a c r R ∅ := by
  obtain ⟨b,hb,hb'⟩ := ((small_cube (d := d) hr).and self_mem_nhdsWithin).exists
  let A : Brick d := ⟨fun _ => -b,fun _ => b,fun _ => neg_lt_self hb'⟩
  have ha : A.carrier ⊆ Metric.ball 0 r := fun _ hx => hb (fun i => abs_le.mpr (hx i))
  refine ⟨R,hR,2*d,1,one_pos,?_⟩
  filter_upwards [eventually_gt_atTop 0] with N hN _ K δ hδ ε hε U t hu hU
  have h := A.reset_run (C := C) (a := a) (K := K) t hN hU (ha.trans hu) hR.le hδ hε
  refine ⟨A.carrier,A.step,?_⟩
  rw [Finset.sum_empty,zero_add]
  exact h.enlarge (empty_subset _) le_rfl (le_add_of_nonneg_right hc.le)

theorem all (hd : 3 ≤ d) (C : Centers B η) (ha : 0 < a) (hc : 0 < c) (hr : 0 < r)
    (hR : 0 < R) (s : Finset (Fin D.g)) : GRun D C a c r R s := by
  induction s using Finset.induction_on generalizing c r R with
  | empty => exact terminal D hc hr hR
  | @insert i s hi ih =>
    obtain ⟨b,hb,he⟩ := cheap hd (half_pos hc)
    obtain ⟨A,hA,r',hr',m,hm,hf⟩ :=
      one C (D.graph i) (D.reflected (.inr i) (.inr i)) ha hr hb
    obtain ⟨δ₁,hδ₁,k,l,hl,hg⟩ := ih (half_pos hc) hr' hb
    refine ⟨min R δ₁,lt_min hR hδ₁,2*d+k,m*l,Nat.mul_pos hm hl,?_⟩
    filter_upwards [hf,hg,eventually_gt_atTop 0] with N hf hg hN hdiv K δ hδ ε hε U t hu hU
    obtain ⟨V,u,hv,hV,hcol⟩ := hf (dvd_trans (dvd_mul_right _ _) hdiv)
    obtain ⟨W,hw,htail⟩ := hg (dvd_trans (dvd_mul_left _ _) hdiv) K δ
      (le_min_iff.mp hδ).2 ε hε V u hv hV
    have h₀ := A.reset_run (C := C) (a := a) (K := K) t hN hU (hA.trans hu) hR.le
      (le_min_iff.mp hδ).1 hε
    have h₁ := (hcol δ ε K).append htail (Family.separate D s i hi)
    have h₂ := h₀.append h₁ (separated_empty_left _)
    have hz : (∑ j ∈ insert i s, (D.G j).cost P N) + tcharge N t U =
        tcharge N t U + ((D.G i).cost P N - tcharge N u V +
          ((∑ j ∈ s, (D.G j).cost P N) + tcharge N u V)) := by
      rw [Finset.sum_insert hi]; abel
    refine ⟨W,hw,?_⟩
    rw [hz]
    exact h₂.enlarge (by simp) (by omega) (by linarith)

end RieszBases.Construction.GraphRun
