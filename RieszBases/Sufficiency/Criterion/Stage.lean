module

public import RieszBases.Sufficiency.Criterion.Patterns
public import RieszBases.Sufficiency.Criterion.Prefix

@[expose] public section

/-!
# A finite set of rows for the synthesis model

On the null exceptional set where the independence hypothesis fails,
replace the entire pattern by the empty pattern. This gives
unconditional pointwise basis statements for use in the product proof.
-/

open Set MeasureTheory Filter
open scoped ENNReal ComplexConjugate

noncomputable section
namespace RieszBases.Criterion

variable {d N J : ℕ} {P A Z : Set (Space d)}

/-- Hypotheses of the analytic criterion in a common context. -/
structure Stage (N : ℕ) (P A Z : Set (Space d)) (J : ℕ) where
  patch : Patch N P A Z
  steps : Steps d J
  pos : 0 < N
  compact : IsCompact P
  bounded : Bornology.IsBounded A
  symmetric : ∀ a, a ∈ A ↔ -a ∈ A
  sub : P ⊆ Z
  adm : steps.Admissible patch
  rectangular : steps.RectangularHeight N P A

theorem measurable_finite_pattern {Y I : Type*} [MeasurableSpace Y] [Finite I]
    (T : Y → Set I) (hm : ∀ i, MeasurableSet {y | i ∈ T y}) :
    @Measurable _ _ _ ⊤ T := by
  intro s _
  have he : T ⁻¹' s = ⋃ u : s, {y | T y = u.val} := by ext; simp
  rw [he]
  refine MeasurableSet.iUnion fun u => ?_
  have h : {y | T y = u.val} = ⋂ i, {y | i ∈ T y ↔ i ∈ u.val} := by
    ext; simp only [Set.mem_ofPred,Set.ext_iff,Set.mem_iInter]
  rw [h]
  refine MeasurableSet.iInter fun i => ?_
  by_cases hi : i ∈ u.val
  · simp only [hi,iff_true]; exact hm i
  · simp only [hi,iff_false]; exact (hm i).compl

instance measurable_singletons_row : MeasurableSingletonClass (Row d J) where
  measurableSet_singleton _ := measurableSet_sum_iff.mpr
    ⟨(Set.to_countable _).measurableSet,(Set.to_countable _).measurableSet⟩

namespace Stage
variable (M : Stage N P A Z J)

def allRows : Set (Row d J) := ⋃ y ∈ cube N d, M.steps.active M.patch y

instance finite_allRows : Fintype M.allRows :=
  (M.steps.active_all_finite M.patch M.pos M.compact.isBounded M.bounded M.adm).fintype

abbrev slot := Fin (Fintype.card M.allRows)

def v (r : M.allRows) : M.patch.locus → ℂ := M.steps.value M.patch r.val

def raw (y : Space d) : Set M.allRows := Subtype.val ⁻¹' M.steps.active M.patch y

open scoped Classical in
def pattern (y : Space d) : Set M.allRows :=
  if y ∈ cube N d ∧ LinearIndependent ℂ (fun r : M.raw y => M.v r.val)
  then M.raw y else ∅

theorem pattern_independent (y : Space d) :
    LinearIndependent ℂ (fun r : M.pattern y => M.v r.val) := by
  by_cases h : y ∈ cube N d ∧ LinearIndependent ℂ (fun r : M.raw y => M.v r.val)
  · rw [pattern,ite_eq_left h]; exact h.2
  · rw [pattern,ite_eq_right h]; exact linearIndependent_empty_type

theorem pattern_ae : ∀ᵐ y ∂volume.restrict (cube N d), M.pattern y = M.raw y := by
  filter_upwards [ae_restrict_mem (μ := volume) measurable_cube,
    ae_all_iff.mpr M.adm.independent] with y hy hi
  refine ite_eq_left ⟨hy,?_⟩
  let f : M.raw y → M.steps.active M.patch y := fun r => ⟨r.val.val,r.property⟩
  exact (M.steps.active_independent M.patch y hi).comp f
    (fun a b h => Subtype.ext (Subtype.ext (congrArg (fun r : M.steps.active M.patch y => r.val) h)))

theorem pattern_mem {y : Space d} {r : M.allRows} (h : r ∈ M.pattern y) :
    y ∈ cube N d ∧ r.val ∈ M.steps.active M.patch y := by
  unfold pattern at h
  split at h
  · rename_i h'; exact ⟨h'.1,h⟩
  · contradiction

theorem raw_measurable : @Measurable _ _ _ ⊤ M.raw :=
  measurable_finite_pattern _ (fun i =>
    M.steps.measurable_active M.patch M.pos M.compact M.adm i.val)

theorem pattern_measurable : @Measurable _ _ _ ⊤ M.pattern := by
  classical
  let : MeasurableSpace (Set M.allRows) := ⊤
  have hp : MeasurableSet {y | LinearIndependent ℂ (fun r : M.raw y => M.v r.val)} :=
    M.raw_measurable (t := {u | LinearIndependent ℂ (fun r : u => M.v r.val)}) trivial
  exact Measurable.ite (measurable_cube.inter hp) M.raw_measurable measurable_const


theorem pattern_size : ∀ᵐ y ∂volume.restrict (cube N d),
    ((M.pattern y).ncard : ℤ) = M.steps.height N P A y := by
  filter_upwards [ae_restrict_mem (μ := volume) measurable_cube,M.pattern_ae] with y hy he
  have heq : Subtype.val '' M.raw y = M.steps.active M.patch y := by
    refine Set.image_preimage_eq_of_subset ?_
    intro r hr
    exact ⟨⟨r,Set.mem_iUnion₂.mpr ⟨y,hy,hr⟩⟩,rfl⟩
  rw [he,← Set.ncard_image_of_injective (M.raw y) Subtype.val_injective,heq]
  exact M.steps.active_ncard M.patch M.sub y
    (fibre_finite M.pos M.compact.isBounded y) (fibre_finite M.pos M.bounded y)
    (fun j => M.steps.added_finite M.patch M.pos M.bounded M.adm j y)

def level (i : M.slot) : Set (Space d) := {y | i.val < (M.pattern y).ncard}

theorem level_measurable (i : M.slot) : MeasurableSet (M.level i) :=
  M.pattern_measurable (t := {u | i.val < u.ncard}) trivial

theorem level_chain (i j : M.slot) : M.level i ⊆ M.level j ∨ M.level j ⊆ M.level i := by
  rcases le_total j.val i.val with h | h
  · exact Or.inl (fun _ hx => lt_of_le_of_lt h hx)
  · exact Or.inr (fun _ hx => lt_of_le_of_lt h hx)

theorem level_sub (i : M.slot) : M.level i ⊆ cube N d := by
  intro y hy
  obtain ⟨r,hr⟩ := Set.nonempty_of_ncard_ne_zero
    (Nat.ne_of_gt ((Nat.zero_le i.val).trans_lt hy))
  exact (M.pattern_mem hr).1

def region : Set (Space d × M.allRows) := {p | p.2 ∈ M.pattern p.1}

theorem measurable_region : MeasurableSet M.region := by
  have he : M.region = ⋃ r, {y | r ∈ M.pattern y} ×ˢ ({r} : Set M.allRows) := by
    ext z; simp only [region,Set.mem_ofPred,Set.mem_iUnion,Set.mem_prod,Set.mem_singleton_iff];
    exact ⟨fun h => ⟨_,h,rfl⟩,by rintro ⟨r,h,e⟩; rw [e]; exact h⟩
  rw [he]
  refine MeasurableSet.iUnion fun r => MeasurableSet.prod ?_ (measurableSet_singleton _)
  exact M.pattern_measurable (t := {u | r ∈ u}) trivial

abbrev baseMeasure (N d : ℕ) := volume.restrict (cube N d)

def freq (N : ℕ) (n : Index d) : Space d := (N : ℝ) • intVec n

theorem level_basis (i : M.slot) :
    ∃ Γ : Set (Index d), IsRieszFamily ((baseMeasure N d).restrict (M.level i))
      (fun n : Γ => e (freq N n)) := by
  obtain ⟨g,r,hg,he⟩ := M.rectangular
  let S := cube N d ∩ {y | (i.val : ℤ) < r y}
  have hS : Folding.Rectangular S := by
    classical
    refine ⟨fun k => insert 0 (insert (1 / (N : ℝ)) (g k)),fun x y h => ?_⟩
    have hr : r x = r y := hg x y fun k a ha => h k _ (by simp [ha])
    have hc : x ∈ cube N d ↔ y ∈ cube N d := forall_congr' fun k =>
      and_congr (h k 0 (by simp)) (by rw [← not_le,← not_le,h k (1 / (N : ℝ)) (by simp)])
    exact and_congr hc (by simp [hr])
  have hs : M.level i =ᵐ[volume] S := by
    have h' := (ae_restrict_iff' measurable_cube).mp (M.pattern_size.and he)
    filter_upwards [h'] with y hy
    refine propext ⟨fun h => ⟨M.level_sub i h,?_⟩,fun h => ?_⟩
    · obtain ⟨h₁,h₂⟩ := hy (M.level_sub i h)
      change (i.val : ℤ) < r y
      rw [← h₂,← h₁]
      exact_mod_cast (show i.val < (M.pattern y).ncard from h)
    · obtain ⟨h₁,h₂⟩ := hy h.1
      have hr : (i.val : ℤ) < r y := h.2
      rw [← h₂,← h₁] at hr
      exact_mod_cast hr
  have hc : ∀ᵐ x ∂volume, x ∈ M.level i → x ∈ Folding.cell N d :=
    Eventually.of_forall fun _ h k => ⟨(M.level_sub i h k).1,(M.level_sub i h k).2.le⟩
  rw [baseMeasure,Measure.restrict_restrict (M.level_measurable i),
    Set.inter_eq_self_of_subset_left (M.level_sub i)]
  exact Folding.lattice_basis_step M.pos hs hS hc

end Stage
end RieszBases.Criterion
