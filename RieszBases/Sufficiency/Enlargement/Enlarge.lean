module

public import RieszBases.Sufficiency.Enlargement.Guard

@[expose] public section

/-!
# Strict nesting of the enlarged pieces

The quadrants are chosen before the enlargement width. Translating an
enlarged later piece then fits strictly inside the preceding piece, since
its own width is strictly smaller.
-/

open Filter Topology MeasureTheory Set
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision

open Criterion Relations Cuts

variable {d : ℕ} {P : Set (Space d)} {B : Normal P} {ρ : ℝ}

namespace Decomposition

variable (D : Decomposition B ρ)

def width (i : Fin D.q) (ε : ℝ) : ℝ := ε / (i.val + 1 : ℝ)

theorem width_lim (i : Fin D.q) :
    Tendsto (D.width i) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Continuous (D.width i) := by unfold width; fun_prop
    simpa [width] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact div_pos (show 0 < ε from hε) (by positivity)

theorem width_bounds (i : Fin D.q) {ε : ℝ} (hε : 0 < ε) :
    0 < D.width i ε ∧ D.width i ε ≤ ε :=
  ⟨div_pos hε (by positivity), div_le_self hε.le (by simp)⟩

theorem width_strict {i j : Fin D.q} (h : i.val + 1 = j.val) {ε : ℝ} (hε : 0 < ε) :
    D.width j ε < D.width i ε := by
  apply div_lt_div_of_pos_left hε (by positivity)
  have he : (i.val:ℝ) < j.val := by exact_mod_cast (show i.val < j.val by omega)
  linarith

theorem choose_guard (i : Fin D.q) :
    ∃ G : Tile.Guard B (D.Q i), ∀ j : Fin D.q, i.val + 1 = j.val →
      ∃ v, move v (D.Q j).carrier ⊆ (D.Q i).carrier ∧
        move v (P ∩ (D.Q j).carrier) ⊆ interior P ∩ G.patch := by
  by_cases h : ∃ j : Fin D.q, i.val + 1 = j.val
  · obtain ⟨j,hj⟩ := h
    obtain ⟨v,hv,hv'⟩ := D.nested i j hj
    have hc : IsCompact (move v (P ∩ (D.Q j).carrier)) :=
      (B.compact.inter_right (D.Q j).closed).image (continuous_const.add continuous_id)
    obtain ⟨G,hG⟩ := (D.Q i).guard_exists B hc hv' ((image_mono inter_subset_right).trans hv)
    refine ⟨G,fun k hk => ?_⟩
    have : k = j := Fin.ext (hk.symm.trans hj)
    subst k
    exact ⟨v,hv,subset_inter hv' hG⟩
  obtain ⟨G,_⟩ := (D.Q i).guard_exists B (isCompact_empty (X := Space d)) (empty_subset _)
    (empty_subset _)
  exact ⟨G,fun j hj => (h ⟨j,hj⟩).elim⟩


structure Enlarged (K : ℕ) (ε : ℝ) where
  tests : Fin D.q → Finset (Cut d)
  card : ∀ i, (tests i).card ≤ 2*d*B.D.card
  width : ∀ i c, c ∈ tests i → 0 ≤ c.ω ∧ c.ω ≤ ε
  quadrants : ∀ i c, c ∈ tests i → c.apices.card ≤ K
  contains : ∀ i, (D.Q i).carrier ⊆ region (tests i)
  close : ∀ i, region (tests i) ⊆ (D.Q i).swell ε
  exterior : ∀ i, region (tests i) \ P = (D.Q i).carrier \ P
  step : ∀ i, BoxStep (region (tests i))
  nested : ∀ i j : Fin D.q, i.val + 1 = j.val →
    ∃ v, move v (P ∩ region (tests j)) ⊆ interior (P ∩ region (tests i))

theorem enlarge : ∃ K : ℕ, ∀ᶠ ε : ℝ in 𝓝[>] 0, Nonempty (D.Enlarged K ε) := by
  choose G hG using D.choose_guard
  let tests (ε : ℝ) (i : Fin D.q) := (G i).tests (D.width i ε)
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, region (tests ε i) \ P = (D.Q i).carrier \ P :=
    eventually_all.mpr fun i => (D.width_lim i).eventually (G i).exterior
  have hn : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i j : Fin D.q, i.val + 1 = j.val →
      ∃ v, move v (P ∩ region (tests ε j)) ⊆ interior (P ∩ region (tests ε i)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i.val + 1 = j.val
    · obtain ⟨v,hv,hs⟩ := hG i j h
      let S : Set (Space d) := (fun z => v+z) ⁻¹' (interior P ∩ (G i).patch)
      have hopen : IsOpen S := (isOpen_interior.inter (G i).open_patch).preimage
        (continuous_const.add continuous_id)
      have hinc : P ∩ (D.Q j).carrier ⊆ S := fun y hy => hs ⟨y,hy,rfl⟩
      have hlim := (D.width_lim j).mono_right nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin,
        hlim.eventually ((D.Q j).eventually_swell B.compact hopen hinc)] with ε hε hsub _
      refine ⟨v, ?_⟩
      rintro _ ⟨x, ⟨hx,hx'⟩,rfl⟩
      have hy := (G j).region_subset (D.width_bounds j hε).1.le hx'
      have hxy : v+x ∈ interior P ∩ (G i).patch := hsub ⟨hx,hy⟩
      rw [interior_inter]
      refine ⟨hxy.1, (G i).inside_region (D.width_bounds i hε).1.le hxy.2 fun e => ?_⟩
      exact ((D.Q i).shifted_swell hv hy e).trans_lt (by linarith [D.width_strict h hε])
    exact Eventually.of_forall fun _ h' => (h h').elim
  refine ⟨∑ i, (G i).count, ?_⟩
  filter_upwards [self_mem_nhdsWithin, he, hn] with ε hε hex hn'
  have hw (i : Fin D.q) := D.width_bounds i (show 0 < ε from hε)
  refine ⟨tests ε, fun i => (G i).tests_card _, ?_, ?_,
    (fun i => (G i).subset_region (hw i).1.le), ?_, hex, fun i => (G i).step (hw i).1.le, hn'⟩
  · intro i c hc
    rw [((G i).width_count hc).1]
    exact ⟨(hw i).1.le,(hw i).2⟩
  · intro i c hc
    exact ((G i).width_count hc).2.trans (Finset.single_le_sum (f := fun j => (G j).count)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  · intro i x hx
    refine ((D.Q i).swell_iff _).mpr fun e => ?_
    exact ((D.Q i).swell_iff _ |>.mp ((G i).region_subset (hw i).1.le hx) e).trans
      (by linarith [(hw i).2])

end Decomposition

end RieszBases.Construction.Subdivision
