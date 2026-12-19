module

public import RieszBases.Sufficiency.Folding.Short
public import RieszBases.Sufficiency.Folding.Count

@[expose] public section

/-!
# Folding on the line and arbitrary single intervals

An order with a sufficiently small positive fractional part reduces
any interval to full and empty levels and at most one short interval.
-/
open Set MeasureTheory

noncomputable section
namespace RieszBases.Folding

private def pointTone (_ _ : Unit) : ℂ := 1

private theorem point_transfer {I : Type*} (p : I → ℤ × Unit) (S : Set (U × Unit)) :
    IsRieszFamily ((unitMeasure.prod Measure.count).restrict S) (fun i => axis pointTone (p i)) ↔
      IsRieszFamily (unitMeasure.restrict {x | (x,()) ∈ S}) (fun i => tone (p i).1) := by
  let T := fun x : U => (x,())
  have he : MeasurableEmbedding T :=
    (show Measurable T by unfold T; fun_prop).measurableEmbedding
      (fun x y h => congrArg Prod.fst h)
  have hm : unitMeasure.prod (Measure.count : Measure Unit) = unitMeasure.map T := by
    rw [Unique.count_eq_dirac, Measure.prod_dirac]
  rw [hm, he.restrict_map, isRieszFamily_map_iff he]
  simp [Function.comp_def,axis,pointTone,T]
  rfl

variable {m : ℕ}

def join [NeZero m] (Γ : Fin m → Set ℤ) : Set ℤ :=
  Prod.fst '' merge (fun j => (fun n => (n,())) '' Γ j)

theorem join_mono [NeZero m] {Γ Δ : Fin m → Set ℤ} (h : ∀ j, Γ j ⊆ Δ j) :
    join Γ ⊆ join Δ := Set.image_mono (merge_mono fun j => Set.image_mono (h j))

theorem line_fold [NeZero m] {S : Set U} (hS : MeasurableSet S) {Γ : Fin m → Set ℤ}
    (h : ∀ j, LineBasis (super S j) (Γ j)) : LineBasis S (join Γ) := by
  let W : Set (U × Unit) := Prod.fst ⁻¹' S
  let Δ := fun j => (fun n => (n,())) '' Γ j
  have full : IsRieszFamily (unitMeasure.prod Measure.count) (axis pointTone) := by
    have h' := (point_transfer id Set.univ).mpr (by
      simp only [Set.mem_univ, Set.ofPred_true, Measure.restrict_univ, id]
      exact tone_full.comp_equiv (Equiv.prodPUnit ℤ))
    rw [Measure.restrict_univ] at h'
    exact h'
  have lift (j : Fin m) : IsRieszFamily ((unitMeasure.prod Measure.count).restrict (level W j))
      (fun i : Δ j => axis pointTone i) := by
    apply on_image (show Function.Injective (fun n : ℤ => (n,()))
      from fun _ _ he => congrArg Prod.fst he)
    exact (point_transfer (fun i : Γ j => (i.val,())) (level W j)).mpr (h j)
  have folded := fold_basis full (hS.preimage measurable_fst) lift
  have ht := (point_transfer (fun p : merge Δ => p.val) W).mp folded
  apply on_image (show Function.Injective (Prod.fst : ℤ × Unit → ℤ)
    from fun _ _ he => Prod.ext he (Subsingleton.elim _ _))
  exact ht

theorem mem_super_start (a : ℝ) (j : Fin m) (t : U) :
    t ∈ super (start a) j ↔ (j.val : ℝ) + t.val < m * a := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have he : (j.val : ℝ) + t.val < m * a ↔ sheet j t ∈ start a := by
    change _ ↔ (sheet j t).val < a
    rw [sheet_val,div_lt_iff₀ hm,mul_comm]
  rw [he]
  have hc : (Set.Iio j).ncard = j.val := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card, ← Set.toFinset_card]
    simp
  have hs : (Set.Iic j).ncard = j.val + 1 := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card, ← Set.toFinset_card]
    simp
  constructor
  · intro h
    change j.val < (sheets m (start a) t).ncard at h
    by_contra hn
    have sub : sheets m (start a) t ⊆ Set.Iio j := by
      intro i hi
      change i < j
      apply lt_of_not_ge
      intro hji
      have hle : sheet j t ≤ sheet i t := (sheet_le _ _ _ _).mpr
        (hji.lt_or_eq.imp_right fun h => ⟨h,le_rfl⟩)
      exact hn (lt_of_le_of_lt (show (sheet j t).val ≤ (sheet i t).val from hle) hi)
    exact h.not_ge ((Set.ncard_le_ncard sub).trans_eq hc)
  · intro h
    have sub : Set.Iic j ⊆ sheets m (start a) t := by
      intro i hi
      have hle : sheet i t ≤ sheet j t := (sheet_le _ _ _ _).mpr
        ((show i ≤ j from hi).lt_or_eq.imp_right fun h => ⟨h,le_rfl⟩)
      exact lt_of_le_of_lt (show (sheet i t).val ≤ (sheet j t).val from hle) h
    exact hs.symm.trans_le (Set.ncard_le_ncard sub)

theorem super_start (a : ℝ) (j : Fin m) :
    super (start a) j = start (m * a - j.val) := by
  ext t
  rw [mem_super_start]
  exact (lt_sub_iff_add_lt').symm

theorem start_empty {a : ℝ} (ha : a ≤ 0) : start a = ∅ :=
  Set.eq_empty_of_forall_notMem fun t h => (ha.trans t.property.1).not_gt h

theorem start_full {a : ℝ} (ha : 1 ≤ a) : start a = Set.univ :=
  Set.eq_univ_of_forall fun t => t.property.2.trans_le ha


theorem short_return (a : ℝ) :
    ∃ (m : ℕ) (k : ℤ), 0 < m ∧ 0 ≤ m * a - k ∧ m * a - k ≤ 1 / 10 := by
  obtain ⟨m,hm,_,hr⟩ := Real.exists_nat_abs_mul_sub_round_le a (by decide : 0 < 9)
  let k := round (m * a)
  have he : |m * a - k| ≤ 1 / 10 := by norm_num at hr; exact hr
  rcases le_or_gt 0 (m * a - k) with h | h
  · exact ⟨m,k,hm,h,(le_abs_self _).trans he⟩
  let d : ℝ := k - m * a
  have hd : 0 < d := by unfold d; linarith
  have hd' : d ≤ 1 / 10 := by unfold d; linarith [(abs_le.mp he).1]
  let n := ⌊1 / d⌋₊
  have hn : (n : ℝ) * d ≤ 1 := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
  have hn' : 1 < (n + 1 : ℝ) * d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have hpos : 0 < n := by
    by_contra! h
    have : n = 0 := by omega
    rw [this] at hn'
    norm_num at hn'
    linarith
  refine ⟨n * m, n * k - 1, Nat.mul_pos hpos hm, ?_⟩
  push_cast
  unfold d at hn hn' hd'
  constructor <;> nlinarith

theorem start_basis (a : ℝ) : ∃ Γ, LineBasis (start a) Γ := by
  obtain ⟨m,k,hm,hk,hk'⟩ := short_return a
  have : NeZero m := ⟨hm.ne'⟩
  have h (j : Fin m) : ∃ Γ, LineBasis (super (start a) j) Γ := by
    rw [super_start]
    by_cases h : m * a - (j.val : ℝ) ≤ 0
    · rw [start_empty h]
      exact ⟨_,unit_empty⟩
    by_cases h' : 1 ≤ m * a - (j.val : ℝ)
    · rw [start_full h']
      exact ⟨_,unit_full⟩
    have he : k ≤ (j.val : ℤ) := by
      by_contra! hn
      have h₀ : (j.val : ℝ) + 1 ≤ k := by exact_mod_cast (Int.add_one_le_of_lt hn)
      linarith
    have he' : (k : ℝ) ≤ j.val := by exact_mod_cast he
    exact short_basis (not_le.mp h) (by linarith)
  choose Γ hΓ using h
  exact ⟨_,line_fold (measurable_start a) hΓ⟩


theorem starts_coherent {L : Set ℝ} (hL : L.Finite) :
    ∃ B : ℝ → Set ℤ, (∀ a, LineBasis (start a) (B a)) ∧
      ∀ a ∈ L, ∀ b ∈ L, a ≤ b → B a ⊆ B b := by
  obtain ⟨C,hC,h⟩ := uniform_bound (fun p : ℝ × ℝ => fun C => (p.2 - p.1)⁻¹ ≤ C)
    (fun _ _ _ h h' => h'.trans h) (hL.prod hL) (fun _ _ => ⟨_,le_rfl⟩)
  obtain ⟨m,hm⟩ := exists_nat_gt C
  have hm' : (0 : ℝ) < m := hC.trans hm
  have : NeZero m := ⟨by exact_mod_cast hm'.ne'⟩
  have hΓ (r : ℝ) : ∃ Γ, LineBasis (start r) Γ ∧ (r ≤ 0 → Γ = ∅) ∧
      (1 ≤ r → Γ = Set.univ) := by
    by_cases h : r ≤ 0
    · rw [start_empty h]
      exact ⟨_,unit_empty,fun _ => rfl,fun _ => by exfalso; linarith⟩
    by_cases h' : 1 ≤ r
    · rw [start_full h']
      exact ⟨_,unit_full,fun _ => by contradiction,fun _ => rfl⟩
    obtain ⟨Γ,hb⟩ := start_basis r
    exact ⟨Γ,hb,fun h => by contradiction,fun h' => by contradiction⟩
  choose Γ hΓ he hf using hΓ
  refine ⟨fun a => join (fun j : Fin m => Γ (m*a-j.val)), ?_, ?_⟩
  · intro a
    apply line_fold (measurable_start a)
    exact fun j => by rw [super_start]; exact hΓ _
  · intro a ha b hb hab
    rcases hab.eq_or_lt with rfl | hab
    · exact Set.Subset.rfl
    have hgap : 1 < (m : ℝ) * (b-a) := by
      rw [← div_lt_iff₀ (sub_pos.mpr hab), one_div]
      exact (h (a,b) ⟨ha,hb⟩).trans_lt hm
    refine join_mono fun j => ?_
    by_cases hj : m*a-(j.val : ℝ) ≤ 0
    · rw [he _ hj]; exact Set.empty_subset _
    rw [hf (m*b-j.val) (by linarith)]
    exact Set.subset_univ _

end RieszBases.Folding
