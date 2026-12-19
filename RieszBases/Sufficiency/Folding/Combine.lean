module

public import RieszBases.Sufficiency.Folding.Arcs

@[expose] public section

/-!
# Coherent systems when the first fibres are single arcs

Partition the base by a map into a finite set K. For a first frequency
n take the union of the cells on which n occurs. Nestedness of the
interval bases makes these unions totally ordered. No sorting or
tie-breaking of the cells is needed.
-/

open Set MeasureTheory

noncomputable section
namespace RieszBases.Folding

variable {Y L K J : Type*} [MeasurableSpace Y]
    [Fintype K] [Fintype J] [Countable L]
    {ν : Measure Y} [IsFiniteMeasure ν] {f : L → Y → ℂ}

def fibres (B : Y → K) (S : K → Set U) := {z : U × Y | z.1 ∈ S (B z.2)}

def rows (D : ℤ → Set K) (A : Set K → Set L) :=
  {p : ℤ × L | p.2 ∈ A (D p.1)}

abbrev AxisBasis (ν : Measure Y) (f : L → Y → ℂ) (S : Set (U × Y)) (Γ : Set (ℤ × L)) :=
  IsRieszFamily ((unitMeasure.prod ν).restrict S) (fun p : Γ => axis f p)

omit [Countable L] in
theorem axis_swap {S : Set (U × Y)} {I : Type*} (p : I → ℤ × L) :
    IsRieszFamily ((unitMeasure.prod ν).restrict S) (fun i => axis f (p i)) ↔
      IsRieszFamily ((ν.prod unitMeasure).restrict (Prod.swap ⁻¹' S))
        (fun i => tensor tone (fun _ => f) (p i)) := by
  have he : MeasurableEmbedding (Prod.swap : Y × U → U × Y) :=
    MeasurableEquiv.prodComm.measurableEmbedding
  have hm : (ν.prod unitMeasure).map Prod.swap = unitMeasure.prod ν :=
    Measure.prod_swap
  rw [← hm,he.restrict_map,isRieszFamily_map_iff he]
  exact iff_of_eq (congrArg _ (show (fun i => axis f (p i) ∘ Prod.swap) =
    (fun i => tensor tone (fun _ => f) (p i)) by
    funext i z; simp [tensor,axis,mul_comm]))

theorem measurable_fibres {B : Y → K} (hB : ∀ A : Set K, MeasurableSet (B ⁻¹' A))
    {S : K → Set U} (hS : ∀ k, MeasurableSet (S k)) :
    MeasurableSet (fibres B S) := by
  have eq : fibres B S = ⋃ k, S k ×ˢ (B ⁻¹' {k}) := by
    ext z; simp [fibres]
  rw [eq]
  exact MeasurableSet.iUnion fun k => (hS k).prod (hB _)

theorem arcs_basis
    (hfull : IsRieszFamily (unitMeasure.prod ν) (axis f)) (hf : ∀ l, MemLp (f l) 2 ν)
    {B : Y → K} (hB : ∀ A : Set K, MeasurableSet (B ⁻¹' A))
    {A : Set K → Set L}
    (hA : ∀ D, IsRieszFamily (ν.restrict (B ⁻¹' D)) (fun l : A D => f l))
    {S : K → Set U} (hS : ∀ k, MeasurableSet (S k))
    {Λ : K → Set ℤ} (hΛ : ∀ k, LineBasis (S k) (Λ k))
    (hchain : ∀ i j, Λ i ⊆ Λ j ∨ Λ j ⊆ Λ i) :
    AxisBasis ν f (fibres B S) (rows (fun n => {k | n ∈ Λ k}) A) := by
  let D := fun n => {k | n ∈ Λ k}
  let W := Prod.swap ⁻¹' fibres B S
  have hw : MeasurableSet W := (measurable_fibres hB hS).preimage measurable_swap
  have ht : IsRieszFamily (ν.prod unitMeasure) (tensor tone (fun _ => f)) := by
    have h := (axis_swap (S := Set.univ) (ν := ν) (f := f) id).mp
      (by rw [Measure.restrict_univ]; exact hfull)
    rw [Set.preimage_univ,Measure.restrict_univ] at h
    exact h
  have hc (i j : ℤ) : B ⁻¹' D i ⊆ B ⁻¹' D j ∨ B ⁻¹' D j ⊆ B ⁻¹' D i := by
    by_cases h : B ⁻¹' D i ⊆ B ⁻¹' D j
    · exact Or.inl h
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp h
    right
    intro y hy
    exact ((hchain (B x) (B y)).resolve_right (fun h => hx' (h hy))) hx
  have he (y : Y) : IsRieszFamily (unitMeasure.restrict (sectionAt W y))
      (fun i : {i | y ∈ B ⁻¹' D i} => tone i) := hΛ (B y)
  have hfin : (Set.range (fun i => (B ⁻¹' D i,f,A (D i)))).Finite :=
    (Set.finite_range (fun E : Set K => (B ⁻¹' E,f,A E))).subset
      (by rintro _ ⟨i,rfl⟩; exact ⟨D i,rfl⟩)
  have hfib : (Set.range (fun y => (sectionAt W y,{i | y ∈ B ⁻¹' D i}))).Finite :=
    (Set.finite_range (fun k => (S k,Λ k))).subset
      (by rintro _ ⟨y,rfl⟩; exact ⟨B y,rfl⟩)
  refine (axis_swap (f := f) _).mpr ?_
  exact tensor_basis hw (fun i => hB (D i)) hc tone_full.memLp (fun _ => hf) ht he
    (fun i => hA (D i)) hfin hfib


def Coherent (ν : Measure Y) (f : L → Y → ℂ) (B : Y → K) (S : J → K → Set U) : Prop :=
  ∃ Γ : J → Set (ℤ × L), (∀ j, AxisBasis ν f (fibres B (S j)) (Γ j)) ∧
    ∀ i j, (∀ k, S i k ⊆ S j k) → Γ i ⊆ Γ j

theorem arcs_coherent
    (hfull : IsRieszFamily (unitMeasure.prod ν) (axis f)) (hf : ∀ l, MemLp (f l) 2 ν)
    {B : Y → K} (hB : ∀ A : Set K, MeasurableSet (B ⁻¹' A))
    {A : Set K → Set L}
    (hA : ∀ D, IsRieszFamily (ν.restrict (B ⁻¹' D)) (fun l : A D => f l))
    (hmono : Monotone A)
    {S : J → K → Set U} (hS : ∀ i k, MeasurableSet (S i k))
    (harc : ∀ i k, IsArc (S i k)) :
    Coherent ν f B S := by
  let len := fun p : J × K => unitMeasure.real (S p.1 p.2)
  obtain ⟨Λ,hΛ,hsub⟩ := starts_coherent (Set.finite_range len)
  let W := fun i k => Λ (len (i,k))
  have hm (i k j l) (h : len (i,k) ≤ len (j,l)) : W i k ⊆ W j l :=
    hsub _ (Set.mem_range_self (i,k)) _ (Set.mem_range_self (j,l)) h
  have hc (i k l) : W i k ⊆ W i l ∨ W i l ⊆ W i k :=
    (le_total (len (i,k)) (len (i,l))).imp (hm _ _ _ _) (hm _ _ _ _)
  have he (i k) : LineBasis (S i k) (W i k) := (harc i k).basis (hΛ _)
  refine ⟨fun i => rows (fun n => {k | n ∈ W i k}) A,
    fun i => arcs_basis hfull hf hB hA (hS i) (he i) (hc i), ?_⟩
  intro i j h p hp
  have hD : {k | p.1 ∈ W i k} ⊆ {k | p.1 ∈ W j k} := by
    intro k hk
    exact hm i k j k (measureReal_mono (h k)) hk
  exact hmono hD hp

end RieszBases.Folding
