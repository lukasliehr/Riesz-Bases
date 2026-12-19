module

public import RieszBases.Sufficiency.Folding.Combine

@[expose] public section

/-!
# Induction on the total number of first-coordinate jumps
-/
open Set MeasureTheory

noncomputable section
namespace RieszBases.Folding

variable {Y L K J : Type*} [MeasurableSpace Y]
    [Fintype K] [Fintype J] [Countable L]
    {ν : Measure Y} [IsFiniteMeasure ν] {f : L → Y → ℂ}

omit [Fintype K] [MeasurableSpace Y] in
theorem level_fibres {m : ℕ} (j : Fin m) (B : Y → K) (S : K → Set U) :
    level (fibres B S) j = fibres B (fun k => super (S k) j) := rfl

theorem super_mono {m : ℕ} (j : Fin m) {S T : Set U} (h : S ⊆ T) :
    super S j ⊆ super T j := fun t ht =>
  lt_of_lt_of_le ht (Set.ncard_le_ncard (show sheets m S t ⊆ sheets m T t
    from fun _ hx => h hx))

omit [Fintype J] in
theorem levels_coherent [StandardBorelSpace Y]
    (hfull : IsRieszFamily (unitMeasure.prod ν) (axis f))
    {B : Y → K} (hB : ∀ A : Set K, MeasurableSet (B ⁻¹' A))
    {S : J → K → Set U} (hS : ∀ i k, MeasurableSet (S i k))
    {m : ℕ} [NeZero m]
    (h : ∀ j : Fin m, Coherent ν f B (fun i k => super (S i k) j)) :
    Coherent ν f B S := by
  unfold Coherent at h
  choose Γ hΓ hsub using h
  refine ⟨fun i => merge (fun j => Γ j i), fun i => ?_, fun i l h => ?_⟩
  · exact fold_basis hfull (measurable_fibres hB (hS i)) (fun j => hΓ j i)
  · exact merge_mono fun j => hsub j i l fun k => super_mono j (h k)

def complexity {S : J → K → Set U} (g : ∀ i k, Jumps (S i k)) :=
  ∑ p : J × K, (g p.1 p.2).pts.card

theorem drop_complexity {S : J → K → Set U} (g : ∀ i k, Jumps (S i k))
    (i : J) (k : K) (hn : 4 ≤ (g i k).pts.card) :
    ∃ m : ℕ, 0 < m ∧ ∀ j : Fin m, ∃ d : ∀ l t, Jumps (super (S l t) j),
      complexity d < complexity g := by
  obtain ⟨m,hm,hg⟩ := (g i k).reducing_order hn
  have : NeZero m := ⟨hm.ne'⟩
  refine ⟨m,hm,fun j => ?_⟩
  have aux (l t) : ∃ f : Jumps (super (S l t) j), f.pts.card ≤ (g l t).pts.card ∧
      (l = i → t = k → f.pts.card < (g l t).pts.card) := by
    by_cases h : l = i ∧ t = k
    · obtain ⟨rfl,rfl⟩ := h
      obtain ⟨f,hf⟩ := hg j
      exact ⟨f,hf.le,fun _ _ => hf⟩
    obtain ⟨f,hf,_⟩ := (g l t).fold j
    exact ⟨f,hf,fun a b => (h ⟨a,b⟩).elim⟩
  choose d hd he using aux
  exact ⟨d, Finset.sum_lt_sum (fun p _ => hd p.1 p.2)
    ⟨(i,k),Finset.mem_univ _,he i k rfl rfl⟩⟩

theorem step_coherent [StandardBorelSpace Y]
    (hfull : IsRieszFamily (unitMeasure.prod ν) (axis f)) (hf : ∀ l, MemLp (f l) 2 ν)
    {B : Y → K} (hB : ∀ A : Set K, MeasurableSet (B ⁻¹' A))
    {A : Set K → Set L}
    (hA : ∀ D, IsRieszFamily (ν.restrict (B ⁻¹' D)) (fun l : A D => f l))
    (hmono : Monotone A)
    {S : J → K → Set U} (hS : ∀ i k, IsStep (S i k)) :
    Coherent ν f B S := by
  suffices hh : ∀ n : ℕ, ∀ T : J → K → Set U, ∀ g : ∀ i k, Jumps (T i k),
      complexity g = n → Coherent ν f B T from
    hh _ _ (fun i k => (hS i k).jumps.some) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T g hg
    by_cases hc : ∀ i k, (g i k).pts.card < 4
    · exact arcs_coherent hfull hf hB hA hmono (fun i k => (g i k).measurable)
        (fun i k => (g i k).arc (hc i k))
    push Not at hc
    obtain ⟨i,k,hk⟩ := hc
    obtain ⟨m,hm,hd⟩ := drop_complexity g i k hk
    have : NeZero m := ⟨hm.ne'⟩
    refine levels_coherent (m := m) hfull hB (fun i k => (g i k).measurable) fun j => ?_
    obtain ⟨d,h⟩ := hd j
    exact ih _ (h.trans_eq hg) _ d rfl

end RieszBases.Folding
