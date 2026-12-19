module

public import RieszBases.Sufficiency.Cuts.Allocation

@[expose] public section

/-!
# Realization of prescribed coordinate tests

This is the uniform site construction and the admissibility conclusion
of the coordinate-cut interface. Only the budget depends on the small
cube radius. The mesh threshold depends on the lower radius and the
finite complexity bound, but not on the thresholds or translations.
-/
open Set MeasureTheory Filter Topology

noncomputable section
namespace RieszBases.Cuts

open Criterion Construction

variable {N d K J : ℕ} {a b η ε τ δ : ℝ} {P : Set (Space d)} {B : Normal P}
    {C : Centers B η} {L : Plan d J} {R : Fin J → ℝ}

theorem allocate (hd : 3 ≤ d) (ha : 0 < a) (hδ : 0 < δ)
    (M : Bank C a) (hL : Limits a δ τ ε K N)
    (hbudget : (Fintype.card (Frame d) : ℝ) * cap K τ (2*K) ≤ a/2)
    (hb : 0 < b) (hb' : b ≤ a/2)
    (h : L.Budget R ((a/16)^(d-1)/4) δ ε K) :
    ∃ S, Reach C a S ∧ S.U = cube0 d b ∧ Nonempty (Allocation M S N ε L R) := by
  classical
  have hp (f : Frame d) := packed_tiles hd ha f (L.requests R f)
    (fun p => h.radius_pos hδ p.val) (by linarith [h.subcost hδ f])
  choose tile rank hi hq hsep using hp
  obtain ⟨S,hr,he,hblank,hstore⟩ :=
    frames_done (L.requests R) tile rank hL h.small hq hi hsep h.card M hbudget b hb hb'
  unfold Request.Stored at hstore
  choose loc land reads using hstore
  let f₀ : Frame d := (⟨0,by omega⟩,fun _ => true)
  obtain ⟨t,ht⟩ := last_site ha (hblank f₀)
  refine ⟨S,hr,he,⟨⟨tile,?_,loc,land,reads,f₀,t,ht⟩⟩⟩
  intro f i j hij x hx hx'
  rcases lt_or_gt_of_ne (show rank f i ≠ rank f j from fun he => hij (hi f he)) with hl | hl
  · exact (tile f i).disjoint _ (hsep _ _ _ hl) hx hx'
  · exact (tile f j).disjoint _ (hsep _ _ _ hl) hx' hx

/-- Uniform coordinate-cut realization, for every available chart system. -/
theorem realization (hd : 3 ≤ d) (C : Centers B η) : RealizationLaw C := by
  filter_upwards [Bank.exists_bank hd C,self_mem_nhdsWithin] with a hm ha
  have ha : 0 < a := ha
  obtain ⟨M⟩ := hm
  refine ⟨(a/16)^(d-1)/4,by positivity,?_⟩
  intro δ hδ K
  obtain ⟨τ,hτ,hbudget,hL⟩ := program_budget ha hδ d K
  refine ⟨τ,hτ,?_⟩
  intro N hN hmesh b hb hb' ε he hε J L R H hv h
  obtain ⟨S,hr,hs,⟨D⟩⟩ := allocate hd ha hδ M (hL N ε hN hmesh he hε) hbudget hb hb' h
  exact (D.ready ha.le h).realized ha.le (by linarith) hv hr hs H

end RieszBases.Cuts
