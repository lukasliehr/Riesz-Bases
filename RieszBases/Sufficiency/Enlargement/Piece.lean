module

public import RieszBases.Sufficiency.Enlargement.Enlarge
public import RieszBases.Sufficiency.Enlargement.AssemblyData

@[expose] public section

/-!
# Size, charge and placement of enlarged pieces
-/

open Filter Topology MeasureTheory Set
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision.Decomposition

open Criterion Relations Cuts

variable {d N K : ℕ} {P : Set (Space d)} {B : Normal P} {ρ ε : ℝ} (D : Decomposition B ρ)

theorem last_val : D.qLast.val + 1 = D.q := by
  have := D.pos
  simp only [qLast]
  omega

theorem qDiam_pos (hd : 1 ≤ d) (i : Fin D.q) : 0 < D.qDiam i := by
  let j : Fin d := ⟨0,hd⟩
  let T := D.Q i
  let x : Space d := WithLp.toLp 2 T.lo
  let y : Space d := WithLp.toLp 2 T.hi
  have hx : x ∈ T.carrier := fun k => ⟨le_rfl, (T.lt k).le⟩
  have hy : y ∈ T.carrier := fun k => ⟨(T.lt k).le, le_rfl⟩
  have hn : x ≠ y := fun h => (T.lt j).ne (congrArg (fun z : Space d => z j) h)
  exact (dist_pos.mpr hn).trans_le (Metric.dist_le_diam_of_mem T.bounded hx hy)

def Narrow (ε : ℝ) : Prop := 0 < ε ∧ ∀ i, 2 * ε ≤ D.qDiam i

theorem narrow_eventually (hd : 1 ≤ d) : ∀ᶠ ε : ℝ in 𝓝[>] 0, D.Narrow ε := by
  refine Eventually.and self_mem_nhdsWithin (eventually_all.mpr fun i => ?_)
  filter_upwards [(gt_mem_nhds (half_pos (D.qDiam_pos hd i))).filter_mono
    nhdsWithin_le_nhds] with ε hε
  linarith

theorem end_ball : ∃ r > 0, ∃ t, Metric.ball t r ⊆ P ∩ (D.Q D.qLast).carrier := by
  obtain ⟨t,ht⟩ := D.inside D.qLast
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ht)
  exact ⟨r,hr,t,h⟩

namespace Enlarged

variable {D} (E : D.Enlarged K ε)

def piece (i : Fin D.q) := P ∩ region (E.tests i)

theorem compact (i : Fin D.q) : IsCompact (E.piece i) :=
  B.compact.inter_right (closed_region _ fun _ hc => (E.width i _ hc).1)

theorem core (i : Fin D.q) : P ∩ (D.Q i).carrier ⊆ E.piece i :=
  inter_subset_inter_right _ (E.contains i)

theorem piece_cost (i : Fin D.q) (hN : 0 < N) (t : Space d) :
    tcharge N t (E.piece i) = tcharge N t (P ∩ (D.Q i).carrier) := by
  have hh : E.piece i = (P ∩ (D.Q i).carrier) ∪
      (region (E.tests i) \ (D.Q i).carrier) := by
    ext x
    have hu := E.contains i (a := x)
    have hv : x ∈ region (E.tests i) ∧ x ∉ P ↔ x ∈ (D.Q i).carrier ∧ x ∉ P :=
      Set.ext_iff.mp (E.exterior i) x
    simp only [piece, mem_inter_iff, mem_union, Set.mem_sdiff]
    constructor
    · rintro ⟨hp,hr⟩
      by_cases h : x ∈ (D.Q i).carrier
      · exact Or.inl ⟨hp,h⟩
      exact Or.inr ⟨hr,h⟩
    · rintro (⟨hp,h⟩|⟨hr,h⟩)
      · exact ⟨hp,hu h⟩
      exact ⟨Classical.byContradiction fun hp => h (hv.mp ⟨hr,hp⟩).1,hr⟩
  have hb := (E.step i).sdiff (D.Q i).boxStep
  rw [hh, tcharge_union hN _ (B.compact.isBounded.subset inter_subset_left) hb.1
    (ae_of_all _ fun _ hx hy => hy.2 hx.2), tcharge_boxStep hN _ hb, add_zero]

theorem change (i : Fin D.q) (hN : 0 < N) (m : Index d) :
    changeCost N ((D.Q i).delta + scaled N m) (E.piece i) = (D.Q i).cost P N := by
  rw [changeCost, periodic_tcharge, E.piece_cost i hN, E.piece_cost i hN]
  rfl

theorem near {i : Fin D.q} (h : D.Narrow ε) {x y : Space d}
    (hx : x ∈ region (E.tests i)) (hy : y ∈ region (E.tests i)) :
    Near (2 * D.qDiam i) x y := by
  obtain ⟨x₀,h₀,he⟩ := (D.Q i).near_swell h.1.le (E.close i hx)
  obtain ⟨y₀,h₁,hf⟩ := (D.Q i).near_swell h.1.le (E.close i hy)
  have hn : Near (D.qDiam i) x₀ y₀ :=
    near_of_dist_le (Metric.dist_le_diam_of_mem (D.Q i).bounded h₀ h₁)
  exact ((he.trans hn).trans hf.symm).mono (by linarith [h.2 i])

theorem freedom {i j : Fin D.q} (h : i.val + 1 = j.val) :
    ∃ v, ∀ᶠ u in 𝓝 v, move u (E.piece j) ⊆ E.piece i := by
  obtain ⟨v,hv⟩ := E.nested i j h
  have he : ∀ᶠ u in 𝓝 v, ∀ x ∈ E.piece j, u+x ∈ E.piece i := by
    refine (E.compact j).eventually_forall_of_forall_eventually ?_
    intro x hx
    exact (continuous_fst.add continuous_snd |>.tendsto (v,x)).eventually
      (mem_interior_iff_mem_nhds.mp (hv ⟨x,hx,rfl⟩))
  exact ⟨v,he.mono fun u hu _ ⟨x,hx,h⟩ => h ▸ hu x hx⟩

end Enlarged

end RieszBases.Construction.Subdivision.Decomposition
