module

public import RieszBases.Sufficiency.Criterion.Model

@[expose] public section

/-!
# Reading the model on the physical lattice sheets
-/

open Set MeasureTheory Filter
open scoped ENNReal

noncomputable section
namespace RieszBases.Criterion

theorem ae_add_countable {I : Type*} [Countable I] {d : ℕ}
    (a : I → Space d) {p : Space d → Prop} (h : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ x ∂volume, ∀ i, p (x + a i) :=
  ae_all_iff.mpr fun i => (measurePreserving_add_right volume (a i)).quasiMeasurePreserving.ae h

theorem mem_shift {d : ℕ} {f : Space d → ℂ} (h : MemLp f 2 volume) (a : Space d) :
    MemLp (fun x => f (x+a)) 2 volume :=
  h.comp_measurePreserving (measurePreserving_add_right volume a)

theorem ae_count_sections {Y I : Type*} [MeasurableSpace Y] [MeasurableSpace I]
    [MeasurableSingletonClass I] [Countable I] {ν : Measure Y} [SFinite ν]
    {p : Y × I → Prop} :
    (∀ᵐ z ∂ν.prod Measure.count, p z) ↔ ∀ᵐ y ∂ν, ∀ i, p (y,i) := by
  rw [Measure.count,Measure.prod_sum_right,Measure.ae_sum_iff,ae_all_iff]
  refine forall_congr' fun i => ?_
  rw [Measure.prod_dirac]
  exact (MeasurableEmbedding.id.prodMk_right i).ae_map_iff

theorem mem_count_section {Y I : Type*} [MeasurableSpace Y] [MeasurableSpace I]
    [MeasurableSingletonClass I] [Countable I] {ν : Measure Y} [SFinite ν]
    {f : Y × I → ℂ} (h : MemLp f 2 (ν.prod Measure.count)) (i : I) :
    MemLp (fun y => f (y,i)) 2 ν := by
  have he : ν.map (fun y => (y,i)) ≤ ν.prod Measure.count := by
    rw [Measure.count,Measure.prod_sum_right,← Measure.prod_dirac]
    exact Measure.le_sum (fun p => ν.prod (Measure.dirac p)) i
  have hg := h.mono_measure he
  exact (memLp_map_measure_iff hg.aestronglyMeasurable
    measurable_prodMk_right.aemeasurable).mp hg

theorem mem_count_prod {Y I : Type*} [MeasurableSpace Y] [MeasurableSpace I]
    [MeasurableSingletonClass I] [Fintype I] {ν : Measure Y}
    {f : Y × I → ℂ} (h : ∀ i, MemLp (fun y => f (y,i)) 2 ν) :
    MemLp f 2 (ν.prod Measure.count) := by
  classical
  have he : f = fun z : Y × I => ∑ i,
      {w : Y × I | w.2 = i}.indicator (fun w => f (w.1,i)) z := by
    funext z
    simp [Set.indicator]
  rw [he]
  refine memLp_finsetSum _ fun i _ => ?_
  exact ((h i).comp_fst Measure.count).indicator
    ((measurable_snd (measurableSet_singleton i)).nullMeasurableSet)


namespace Stage

variable {d N J : ℕ} {P A Z : Set (Space d)} (M : Stage N P A Z J)

theorem ae_model_iff {p : Space d × M.allRows → Prop} :
    (∀ᵐ z ∂M.modelMeasure, p z) ↔
      ∀ᵐ y ∂volume, y ∈ cube N d → ∀ r : M.allRows, r.val ∈ M.steps.active M.patch y → p (y,r) := by
  rw [modelMeasure,ae_restrict_iff' M.measurable_region,ae_count_sections,
    ← ae_restrict_iff' measurable_cube]
  exact eventually_congr (M.pattern_ae.mono fun y he => by
    change (∀ r, r ∈ M.pattern y → p (y,r)) ↔ _
    rw [he]; rfl)

theorem row_mem {r : Row d J} {y : Space d} (hy : y ∈ cube N d)
    (hr : r ∈ M.steps.active M.patch y) : r ∈ M.allRows :=
  Set.mem_iUnion₂.mpr ⟨y,hy,hr⟩

open scoped Classical in
def read (g : M.G) (r : Row d J) (y : Space d) : ℂ :=
  if hr : r ∈ M.allRows then
    (if y ∈ cube N d ∧ r ∈ M.steps.active M.patch y then g (y,⟨r,hr⟩) else 0)
  else 0

theorem read_value (g : M.G) (r : M.allRows) (y : Space d) (hy : y ∈ cube N d)
    (hr : r.val ∈ M.steps.active M.patch y) :
    M.read g r.val y = g (y,r) := by simp [read,r.property,hy,hr]

theorem read_support (g : M.G) {r : Row d J} {y : Space d} (h : M.read g r y ≠ 0) :
    y ∈ cube N d ∧ r ∈ M.steps.active M.patch y := by
  unfold read at h
  split_ifs at h <;> first | assumption | contradiction

theorem mem_read (g : M.G) (r : Row d J) : MemLp (M.read g r) 2 volume := by
  classical
  by_cases hr : r ∈ M.allRows
  · have h := (memLp_indicator_iff_restrict M.measurable_region.nullMeasurableSet).mpr
      (Lp.memLp g)
    have h' := mem_count_section h (⟨r,hr⟩ : M.allRows)
    have he := (memLp_indicator_iff_restrict measurable_cube.nullMeasurableSet).mpr h'
    refine he.ae_eq ?_
    have hp := (ae_restrict_iff' measurable_cube).mp M.pattern_ae
    filter_upwards [hp] with y hy
    by_cases h : y ∈ cube N d
    · simp [read,hr,h,region,Set.indicator,hy h,raw]
    · simp [read,hr,h,Set.indicator]
  · have he : M.read g r = 0 := by funext y; simp [read,hr]
    rw [he]; exact MemLp.zero


include M in
theorem signed_mem (s : Bool) {x : Space d} : signed s x ∈ A ↔ x ∈ A := by
  cases s
  · exact (M.symmetric x).symm
  · rfl

theorem layer_sub (j : Fin J) : M.steps.layer j ⊆ A := by
  exact Set.sdiff_subset.trans ((M.adm.nested (Fin.zero_le _)).trans (le_of_eq M.adm.start))

theorem layer_exists {x : Space d} (hx : x ∈ A) : ∃ j, x ∈ M.steps.layer j := by
  by_contra! h
  have hall (j : Fin (J+1)) : x ∈ M.steps.U j := by
    induction j using Fin.induction with
    | zero => rwa [M.adm.start]
    | succ k ih =>
      by_contra hn
      exact h k ⟨ih,hn⟩
  have := hall (Fin.last J)
  rw [M.adm.finish] at this
  contradiction

theorem layer_unique {x : Space d} {j k : Fin J} (hj : x ∈ M.steps.layer j)
    (hk : x ∈ M.steps.layer k) : j = k := by
  rcases lt_trichotomy j k with h | h | h
  · exact (hj.2 (M.adm.nested (show j.succ ≤ k.castSucc from h) hk.1)).elim
  · exact h
  · exact (hk.2 (M.adm.nested (show k.succ ≤ j.castSucc from h) hj.1)).elim

def move (j : Fin J) (s : Bool) (x : Space d) := x + signed s (M.steps.t j)

theorem undo_move (j : Fin J) (s : Bool) (x : Space d) (y : Space d) (m : Index d)
    (he : y + scaled N m = M.move j s x) :
    M.steps.undo N j y (s,m) = signed s x := by
  simp only [Steps.undo,he,move,signed_add,signed_involutive,add_sub_cancel_right]

theorem move_undo (j : Fin J) (s : Bool) (y : Space d) (m : Index d) :
    M.move j s (signed s (M.steps.undo N j y (s,m))) = y + scaled N m := by
  cases s <;> simp [Steps.undo,move,signed]; abel

/-- Recover the value on the unique translated sheet occupied by x
with the indicated sign. All other terms are zero by definition. -/
def along (g : M.G) (s : Bool) (x : Space d) : ℂ :=
  ∑ r : M.allRows, match r.val with
    | .inl _ => 0
    | .inr (j,t,m) =>
      if t = s then M.read g r.val (M.move j s x - scaled N m) else 0

theorem mem_along (g : M.G) (s : Bool) : MemLp (M.along g s) 2 volume := by
  refine memLp_finsetSum _ fun r _ => ?_
  cases he : r.val with
  | inl n => exact MemLp.zero
  | inr p =>
    obtain ⟨j,t,m⟩ := p
    by_cases h : t = s
    · simp only [h,ite_true,move,show ∀ x : Space d, x + signed s (M.steps.t j) - scaled N m =
        x + (signed s (M.steps.t j) - scaled N m) from fun _ => add_sub_assoc _ _ _]
      exact mem_shift (M.mem_read _ _) _
    · simp only [ite_eq_right h]; exact MemLp.zero


theorem along_eq (g : M.G) (s : Bool) {x : Space d} {j : Fin J}
    (hj : signed s x ∈ M.steps.layer j) {y : Space d} (hy : y ∈ cube N d) {m : Index d}
    (he : y + scaled N m = M.move j s x) :
    M.along g s x = M.read g (.inr (j,s,m)) y := by
  classical
  have hr : Sum.inr (j,s,m) ∈ M.steps.active M.patch y := by
    change M.steps.undo N j y (s,m) ∈ M.steps.layer j
    rw [M.undo_move _ _ _ _ _ he]
    exact hj
  let r : M.allRows := ⟨_,M.row_mem hy hr⟩
  unfold along
  rw [Finset.sum_eq_single r]
  · simp [r,← he]
  · rintro ⟨n|⟨k,t,l⟩,h⟩ _ hne
    · rfl
    by_cases ht : t = s
    · subst t
      simp only [ite_true]
      by_contra hn
      obtain ⟨hy',ha⟩ := M.read_support g hn
      have e : M.move k s x - scaled N l + scaled N l = M.move k s x := sub_add_cancel _ _
      change M.steps.undo N k _ (s,l) ∈ M.steps.layer k at ha
      rw [M.undo_move k s x _ l e] at ha
      obtain rfl := M.layer_unique hj ha
      have hl : m = l := by
        rw [← address_add M.pos hy m,he,← e,address_add M.pos hy' l]
      exact hne (Subtype.ext (by simp [r,hl]))
    · simp [ht]
  · simp

end Stage
end RieszBases.Criterion
