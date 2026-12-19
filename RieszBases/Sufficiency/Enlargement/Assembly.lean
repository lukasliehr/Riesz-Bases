module

public import RieszBases.Sufficiency.Enlargement.Budget

@[expose] public section

/-!
# Assembly of the Q-box block in Section 6.4
-/

open Filter Topology MeasureTheory Set
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision.Decomposition

open Criterion Relations Cuts

variable {d N K : ℕ} {P : Set (Space d)} {B : Normal P} {ρ ε a b η : ℝ} (D : Decomposition B ρ)

theorem ae_signed_unique :
    ∀ᵐ x ∂volume, ∀ (i : Fin D.q) (s : Bool) (j : Fin D.q) (t : Bool),
      signed s x ∈ (D.Q i).carrier → signed t x ∈ (D.Q j).carrier → i = j ∧ s = t := by
  have he : ∀ᵐ x ∂volume, ∀ i : Fin D.q, x ∈ (D.Q i).carrier → x ∈ interior (D.Q i).carrier := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [(D.Q i).ae_interior] with x hx using (iff_of_eq hx).mpr
  have hn : ∀ᵐ x ∂volume, ∀ i : Fin D.q, x ∈ -(D.Q i).carrier → x ∈ interior (-(D.Q i).carrier) := by
    refine ae_all_iff.mpr fun i => ?_
    have hh := interior_ae_eq_of_null_frontier
      (Convex.addHaar_frontier volume (D.Q i).convex.neg)
    filter_upwards [hh] with x hx using (iff_of_eq hx).mpr
  filter_upwards [he,hn,(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae he]
    with x h₁ h₂ h₃ i s j t hi hj
  have hu {y} (h : ∀ i, y ∈ (D.Q i).carrier → y ∈ interior (D.Q i).carrier)
      (hx : y ∈ (D.Q i).carrier) (hy : y ∈ (D.Q j).carrier) : i = j := by
    by_contra hij
    exact Set.disjoint_left.mp (D.separate (.inl i) (.inl j) (by simpa using hij))
      (h _ hx) (h _ hy)
  cases s <;> cases t
  · exact ⟨hu (y := -x) h₃ hi hj,rfl⟩
  · exact (Set.disjoint_left.mp (D.reflected (.inl j) (.inl i)) (h₁ j hj) (h₂ i hi)).elim
  · exact (Set.disjoint_left.mp (D.reflected (.inl i) (.inl j)) (h₁ i hi) (h₂ j hj)).elim
  exact ⟨hu h₁ hi hj,rfl⟩

namespace Positions

variable {D} {E : D.Enlarged K ε} {anchor : Space d} (L : Positions E N anchor)

theorem out_carrier (hε : D.Narrow ε) {x : Space d} {i : Fin D.q} {s : Bool}
    (h : x ∈ (L.op b i).out P s) : signed s x ∈ (D.Q i).carrier := by
  have he := h.2
  rw [L.op_V hε, E.exterior] at he
  exact he.1

theorem run (C : Centers B η) (hb : 0 < b) (hs : ∀ i, 2 * D.qDiam i ≤ b)
    (ht : 4*b ≤ min (4*η) (5*a)) {K' : ℕ} (hK : K ≤ K') {δ : ℝ}
    (hδ : ∀ i, δ ≤ D.radius b i) (ha : anchor ∈ P ∩ (D.Q D.qLast).carrier)
    (hε : D.Narrow ε) (hN : 0 < N) :
    Run C a δ ε K' N (cube0 d b) (L.dst D.qLast) (⋃ i, (D.Q i).carrier)
      D.qCount (qBudget (B := B) (ρ := ρ) b)
      ((∑ i, (D.Q i).cost P N) - tcharge N (L.nextTranslation D.qLast) (L.dst D.qLast)) := by
  have hl := L.legal ha hε C hb hs ht hK hδ
  refine ⟨D.q,L.op b,D.pos,L.sequence b,hl,?_,?_,L.card_sum _,L.cost_sum hb,L.amount_sum C hN hl⟩
  · exact ae_of_all _ fun _ i _ h => mem_iUnion.mpr ⟨i,L.out_carrier hε h⟩
  filter_upwards [D.ae_signed_unique] with x hx i s j t h₁ h₂
  exact hx _ _ _ _ (L.out_carrier hε h₁) (L.out_carrier hε h₂)

end Positions

theorem qRun (C : Centers B η) (hd : 1 ≤ d) (hb : 0 < b)
    (hfirst : ∀ i, 2 * D.qDiam i ≤ b) (hsB : 4*b ≤ min (4*η) (5*a)) :
    D.QRun C a b := by
  obtain ⟨r, hr, z, hz⟩ := D.end_ball
  obtain ⟨δ, hδ, hδ'⟩ := D.radius_lower hd b
  obtain ⟨K₀,hK₀⟩ := D.enlarge
  refine ⟨r,hr,δ,hδ,K₀,?_⟩
  filter_upwards [hK₀,D.narrow_eventually hd] with ε h hε
  obtain ⟨E⟩ := h
  filter_upwards [E.positions hd z,eventually_gt_atTop 0] with N hL hN
  obtain ⟨L⟩ := hL
  have ha := hz (Metric.mem_ball_self hr)
  intro K hK δ' hδ''
  exact ⟨_,_,L.dst_ball hz,L.dst_cube ha hε _,L.reset,
    L.run C hb hfirst hsB hK (fun i => hδ''.trans (hδ' i)) ha hε hN⟩

end RieszBases.Construction.Subdivision.Decomposition
