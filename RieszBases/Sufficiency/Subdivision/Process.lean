module

public import RieszBases.Sufficiency.Subdivision.Budget

@[expose] public section

/-!
# Finite assembly over the grid cells of one face

The old boxes stay fixed while the mesh sizes in separate cell interiors
are chosen successively. Half of the remaining budget suffices for the
next cell. The full interior of the previous pieces determines an upper
bound for all the new diameters.
-/

open Filter Topology MeasureTheory Set Metric
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision

open Criterion Relations

variable {d : ℕ} {P : Set (Space d)} {B : Normal P} {T : Parent B}
  {A : Finset (Plane d)} {M h : ℝ} {p : Space d}
  {s : Finset (Placed T M)} {U : Tile d}

/-- A fresh stock assembled above one set of grid cells. -/
structure Over (s : Finset (Placed T M)) (A : Finset (Plane d)) (C : Finset (Tile d))
    (q : Stock T M) : Prop where
  where_in : ∀ X ∈ q.batch.all, ∃ U ∈ C, X.carrier ⊆ U.carrier
  old : ∀ X ∈ q.batch.all, ∀ R ∈ s, Separated X R.tile
  covers : ∀ x, (∃ U ∈ C, x ∈ U.carrier) →
    ∃ R ∈ q.seen, Touch A R ∧ x ∈ cylinder (chart A).keep R.tile
  positive : (chart A).keep.card < d-1 → C.Nonempty → q.batch.low ≠ []

theorem process_cells (ha : T.Relevant A) (hM : 4 ≤ M)
    (hs : (chart A).scale ≤ M)
    (C : Finset (Tile d)) (hc : ∀ U ∈ C, Cell s A p U)
    (hd : ∀ U ∈ C, ∀ V ∈ C, U ≠ V → Separated U V)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ q : Stock T M, Over s A C q ∧ q.batch.Within r ∧ q.batch.budget < δ := by
  classical
  induction C using Finset.induction_on generalizing r δ with
  | empty =>
    refine ⟨Stock.empty T M, ⟨?_,?_,?_,?_⟩,Batch.empty_within _,?_⟩
    · simp [Stock.empty,Batch.empty,Batch.all]
    · simp [Stock.empty,Batch.empty,Batch.all]
    · simp
    · simp
    · simpa [Stock.empty,Batch.empty,Batch.budget] using hδ
  | @insert V C hv ih =>
    have hsub : C ⊆ insert V C := Finset.subset_insert _ _
    have hhalf := half_pos hδ
    obtain ⟨q,hq,hqr,hqδ⟩ := ih (fun U h => hc U (hsub h))
      (fun U h V h' => hd U (hsub h) V (hsub h')) hr hhalf
    obtain ⟨r',hr',hle,hn⟩ := q.valid.cap hr
    obtain ⟨h,f,hfr,hfδ⟩ := exists_form (hc V (Finset.mem_insert_self _ _)) ha hM hs hr' hhalf
    have hsep : q.batch.Apart f.stock.batch := by
      intro X hx Y hy
      obtain ⟨W,hw,he⟩ := hq.where_in X hx
      have hne : W ≠ V := by rintro rfl; exact hv hw
      exact (hd W (hsub hw) V (Finset.mem_insert_self _ _) hne).sub he (f.stock_sub hy)
    obtain ⟨b,hb,hb'⟩ := q.append_spec f.stock hsep
      (fun Y hY => hn Y (hfr _ (List.mem_append_left _ hY)))
    refine ⟨b,⟨?_,?_,?_,?_⟩,?_,?_⟩
    · intro X hx
      rw [hb,Batch.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨W,hw,he⟩ := hq.where_in X hx
        exact ⟨W,hsub hw,he⟩
      exact ⟨V,Finset.mem_insert_self _ _,f.stock_sub hx⟩
    · intro X hx R hR
      rw [hb,Batch.mem_append] at hx
      exact hx.elim (fun h => hq.old X h _ hR) (fun h => f.stock_old h hR)
    · rintro x ⟨W,hw,hx⟩
      rcases Finset.mem_insert.mp hw with rfl | hw
      · obtain ⟨R,hR,ht,hy⟩ := f.stock_cover hx
        exact ⟨R,(hb' R).mpr (.inr hR),ht,hy⟩
      obtain ⟨R,hR,ht,hy⟩ := hq.covers _ ⟨_,hw,hx⟩
      exact ⟨R,(hb' R).mpr (.inl hR),ht,hy⟩
    · intro hdim _ he
      rw [hb] at he
      exact f.stock_ne hdim (List.append_eq_nil_iff.mp he).2
    · rw [hb]; exact hqr.append (hfr.mono hle)
    · rw [hb,Batch.budget_append]; linarith

theorem process_face (q : Stock T M) (ha : T.Relevant A) (hM : 4 ≤ M)
    (hs : (chart A).scale ≤ M) (hc : BoundaryCovered q.seen A)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ b : Stock T M, q.seen ⊆ b.seen ∧
      (∀ x ∈ T.face A, Covers b.seen x) ∧
      (q.batch.Within r → b.batch.Within r) ∧ b.batch.budget < q.batch.budget + δ ∧
      (q.batch.low ≠ [] → b.batch.low ≠ []) ∧
      (q.seen = ∅ → (chart A).keep.card < d-1 → b.batch.low ≠ []) := by
  classical
  obtain ⟨p,hp⟩ := ha.1
  obtain ⟨C,hC,hsep,hcover⟩ := exists_cells ha hp.mem hc
  obtain ⟨r',hr',hle,hn⟩ := q.valid.cap hr
  obtain ⟨w,hw,hwr,hwδ⟩ := process_cells ha hM hs C hC hsep hr' hδ
  have hh : q.batch.Apart w.batch := by
    intro X hX Y hY
    obtain ⟨R,hR,rfl⟩ := (q.mem X).mp hX
    exact (hw.old Y hY R hR).symm
  obtain ⟨b,hb,hb'⟩ := q.append_spec w hh
    (fun Y hY => hn Y (hwr _ (List.mem_append_left _ hY)))
  have hsub : q.seen ⊆ b.seen := fun _ h => (hb' _).mpr (.inl h)
  refine ⟨b,hsub,?_,?_,?_,?_,?_⟩
  · intro x hx
    by_cases he : active T.planes x = A
    · refine lift_cover hp.mem hM hs (show T.OpenFace A x from ⟨hx.1,he⟩) ?_
      intro y hy hf
      rcases hcover y hy hf with ⟨R,hR,ht,hc⟩ | h
      · exact ⟨R,hsub hR,ht,hc⟩
      obtain ⟨R,hR,ht,hc⟩ := hw.covers _ h
      exact ⟨R,(hb' R).mpr (.inr hR),ht,hc⟩
    exact (hc x hx he).mono hsub
  · rw [hb]
    exact fun h => h.append (hwr.mono hle)
  · rw [hb,Batch.budget_append]; linarith
  · intro h he
    rw [hb] at he
    exact h (List.append_eq_nil_iff.mp he).1
  · intro he hdim h
    have hne : C.Nonempty := by
      rcases hcover p hp.1.2 ((project_fix hp.mem hp.mem).symm ▸ hp.mem) with ⟨R,hR,_⟩ | ⟨U,hU,_⟩
      · simp [he] at hR
      exact ⟨U,hU⟩
    rw [hb] at h
    exact hw.positive hdim hne (List.append_eq_nil_iff.mp h).2

end RieszBases.Construction.Subdivision
