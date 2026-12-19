module

public import RieszBases.Sufficiency.Geometry.Brick

@[expose] public section

/-!
# Common rectangular refinement

Partition a closed box along the sides of finitely many others.
The resulting cells have pairwise disjoint interiors. If an old closed
box meets the open part of a cell it contains the whole closed cell.
-/

open Filter Topology MeasureTheory Set

noncomputable section

namespace RieszBases.Construction.Brick

open Criterion

variable {d : ℕ}

def aligned (G : Fin d → Finset ℝ) (R : Brick d) : Prop :=
  ∀ i, R.lo i ∈ G i ∧ R.hi i ∈ G i

def Cell (G : Fin d → Finset ℝ) (R : Brick d) : Prop :=
  aligned G R ∧ ∀ i, ∀ t ∈ G i, t ≤ R.lo i ∨ R.hi i ≤ t

variable {G : Fin d → Finset ℝ} {Q R : Brick d}

theorem finite_cells (G : Fin d → Finset ℝ) : {R | Cell G R}.Finite := by
  let V := Set.univ.pi (fun i => (G i : Set ℝ))
  have hf : V.Finite := Set.Finite.pi (fun i => (G i).finite_toSet)
  refine Set.Finite.of_injOn (f := fun R : Brick d => (R.lo,R.hi)) ?_ ?_ (hf.prod hf)
  · intro R h
    exact ⟨fun i _ => (h.1 i).1,fun i _ => (h.1 i).2⟩
  · intro R _ Q _ h
    cases R
    cases Q
    simp_all

theorem Cell.covers (hc : Cell G R) (hq : aligned G Q)
    {x : Space d} (hx : x ∈ R.core) (hy : x ∈ Q.carrier) : R.carrier ⊆ Q.carrier := by
  intro z hz i
  have ha := hc.2 i _ (hq i).1
  have hb := hc.2 i _ (hq i).2
  obtain ⟨h₁,h₂⟩ := hx i
  obtain ⟨h₃,h₄⟩ := hy i
  obtain ⟨h₅,h₆⟩ := hz i
  constructor <;> rcases ha with ha | ha <;> rcases hb with hb | hb <;> linarith

theorem Cell.unique (hc : Cell G R) (hc' : Cell G Q)
    {x : Space d} (hx : x ∈ R.core) (hy : x ∈ Q.core) : R = Q := by
  have hends (i) : R.lo i = Q.lo i ∧ R.hi i = Q.hi i := by
    obtain ⟨h₁,h₂⟩ := hx i
    obtain ⟨h₃,h₄⟩ := hy i
    have ha := (hc.2 i _ (hc'.1 i).1).resolve_right (by linarith)
    have hb := (hc.2 i _ (hc'.1 i).2).resolve_left (by linarith)
    have ha' := (hc'.2 i _ (hc.1 i).1).resolve_right (by linarith)
    have hb' := (hc'.2 i _ (hc.1 i).2).resolve_left (by linarith)
    exact ⟨ha.antisymm ha' |>.symm,hb.antisymm hb'⟩
  have h1 := funext fun i => (hends i).1
  have h2 := funext fun i => (hends i).2
  cases R
  cases Q
  simp_all

theorem exists_bounds (s : Finset ℝ) {a b x : ℝ} (ha : a ∈ s) (hb : b ∈ s)
    (hx : a ≤ x ∧ x ≤ b) (h : ∀ t ∈ s, x ≠ t) :
    ∃ l ∈ s, ∃ r ∈ s, l < x ∧ x < r ∧ ∀ t ∈ s, t ≤ l ∨ r ≤ t := by
  let L := s.filter (· < x)
  let H := s.filter (x < ·)
  have hl : L.Nonempty := ⟨_,Finset.mem_filter.mpr ⟨ha,lt_of_le_of_ne hx.1 (h _ ha).symm⟩⟩
  have hr : H.Nonempty := ⟨_,Finset.mem_filter.mpr ⟨hb,lt_of_le_of_ne hx.2 (h _ hb)⟩⟩
  obtain ⟨hl',hle⟩ := Finset.mem_filter.mp (L.max'_mem hl)
  obtain ⟨hr',hre⟩ := Finset.mem_filter.mp (H.min'_mem hr)
  refine ⟨_,hl',_,hr',hle,hre,fun t ht => ?_⟩
  rcases (h _ ht).lt_or_gt with he | he
  · exact Or.inr (H.min'_le _ (Finset.mem_filter.mpr ⟨ht,he⟩))
  · exact Or.inl (L.le_max' _ (Finset.mem_filter.mpr ⟨ht,he⟩))

theorem ae_cell (hq : aligned G Q) :
    ∀ᵐ x ∂volume, x ∈ Q.carrier → ∃ R, Cell G R ∧ R.carrier ⊆ Q.carrier ∧ x ∈ R.core := by
  have h : ∀ᵐ x : Space d ∂volume, ∀ i, ∀ a ∈ G i, x i ≠ a := by
    rw [ae_all_iff]; intro i
    rw [eventually_all_finset]; exact fun a _ => ae_coord_ne i a
  filter_upwards [h] with x hx hq'
  have hex (i : Fin d) : ∃ l r, l ∈ G i ∧ r ∈ G i ∧ l < x i ∧ x i < r ∧
      ∀ t ∈ G i, t ≤ l ∨ r ≤ t := by
    obtain ⟨l,hl,r,hr,h1,h2,h3⟩ :=
      exists_bounds _ (hq i).1 (hq i).2 (hq' i) (hx i)
    exact ⟨l,r,hl,hr,h1,h2,h3⟩
  choose l r hl hr h1 h2 h3 using hex
  let R : Brick d := ⟨l,r,fun i => (h1 i).trans (h2 i)⟩
  have hR : Cell G R := ⟨fun i => ⟨hl i,hr i⟩,h3⟩
  have hmem : x ∈ R.core := fun i => ⟨h1 i,h2 i⟩
  exact ⟨R,hR,hR.covers hq hmem hq',hmem⟩

/-- A common refinement of a prototype box by any finite list of other boxes. -/
theorem refine_by (Q : Brick d) {F : Set (Brick d)} (hF : F.Finite) :
    ∃ cells : Finset (Brick d),
      (∀ R ∈ cells, R.carrier ⊆ Q.carrier) ∧
      (∀ R ∈ cells, ∀ W ∈ F, ∀ x ∈ R.core, x ∈ W.carrier → R.carrier ⊆ W.carrier) ∧
      (∀ R ∈ cells, ∀ R' ∈ cells, ∀ x ∈ R.core, x ∈ R'.core → R = R') ∧
      ∀ᵐ x ∂volume, x ∈ Q.carrier → ∃ R ∈ cells, x ∈ R.core := by
  classical
  let H := (hF.insert Q).toFinset
  let G := fun i => H.biUnion (fun R => ({R.lo i, R.hi i} : Finset ℝ))
  have halign (W) (hw : W ∈ insert Q F) : aligned G W := by
    have hh : W ∈ H := (hF.insert Q).mem_toFinset.mpr hw
    exact fun i => ⟨Finset.mem_biUnion.mpr ⟨W,hh,by simp⟩,
      Finset.mem_biUnion.mpr ⟨W,hh,by simp⟩⟩
  let A := (finite_cells G).toFinset.filter fun R => R.carrier ⊆ Q.carrier
  have ha (R) : R ∈ A ↔ Cell G R ∧ R.carrier ⊆ Q.carrier := by simp [A]
  refine ⟨A, fun R h => ((ha R).mp h).2, ?_, ?_, ?_⟩
  · intro R h W hw x hx hy
    exact ((ha R).mp h).1.covers (halign W (Or.inr hw)) hx hy
  · intro R h R' h' x hx hy
    exact ((ha R).mp h).1.unique ((ha R').mp h').1 hx hy
  · filter_upwards [ae_cell (halign Q (Or.inl rfl))] with x hx h
    obtain ⟨R,hR,hs,hh⟩ := hx h
    exact ⟨R,(ha _).mpr ⟨hR,hs⟩,hh⟩

end RieszBases.Construction.Brick
