module

public import RieszBases.Sufficiency.Criterion.Steps

@[expose] public section

/-!
# Choosing the initial columns and adjoining successive blocks
-/
open Set Module

noncomputable section
namespace RieszBases.Criterion

section Abstract

variable {ι W : Type*} [AddCommGroup W] [Module ℂ W]

/-- At each grade, independence modulo a space containing all earlier
columns suffices for independence of the whole family. -/
theorem independent_by_grade {J : ℕ} (a : ι → Fin (J+1)) (v : ι → W)
    (V : Fin (J+1) → Submodule ℂ W)
    (hprev : ∀ i j, a i < j → v i ∈ V j)
    (h : ∀ j, LinearIndependent ℂ (fun i : {i | a i = j} => (V j).mkQ (v i))) :
    LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff']
  intro s c he i hi
  by_contra hn
  let t := s.filter (fun k => c k ≠ 0)
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image t a
    ⟨i,Finset.mem_filter.mpr ⟨hi,hn⟩⟩
  let j := a k
  have he' : ∑ r ∈ s.subtype (fun i => a i = j),
      c r.val • (V j).mkQ (v r.val) = 0 := by
    rw [Finset.sum_subtype_eq_sum_filter (fun r => c r • (V j).mkQ (v r))]
    calc
      _ = ∑ r ∈ s, c r • (V j).mkQ (v r) := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hr' => ?_
        by_cases hc : c r = 0
        · rw [hc,zero_smul]
        have hl : a r < j := lt_of_le_of_ne (hmax _ (Finset.mem_filter.mpr ⟨hr,hc⟩))
          (fun h => hr' (Finset.mem_filter.mpr ⟨hr,h⟩))
        have hz : (V j).mkQ (v r) = 0 := by
          rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
          exact hprev r j hl
        rw [hz,smul_zero]
      _ = 0 := by rw [← map_zero (V j).mkQ, ← he,map_sum]; simp
  exact (Finset.mem_filter.mp hk).2
    (linearIndependent_iff'.mp (h j) _ (fun r => c r.val) he' ⟨k,rfl⟩
      (by simpa using (Finset.mem_filter.mp hk).1))

theorem independent_subset (v : ι → W) (s : Set ι) :
    ∃ t : Set ι, t ⊆ s ∧ Submodule.span ℂ (v '' t) = Submodule.span ℂ (v '' s) ∧
      LinearIndependent ℂ (fun i : t => v i) := by
  obtain ⟨κ,a,ha,hs,hi⟩ := exists_linearIndependent' ℂ (fun i : s => v i)
  let f := fun i : κ => (a i).val
  have hf : Function.Injective f := Subtype.val_injective.comp ha
  refine ⟨Set.range f, by rintro _ ⟨i,rfl⟩; exact (a i).property, ?_, ?_⟩
  · rw [← Set.range_comp, Set.image_eq_range]
    exact hs
  · let e := (Equiv.ofInjective f hf).symm
    have eq : (fun i : Set.range f => v i) = ((fun i : s => v i) ∘ a) ∘ e := by
      funext i
      exact congrArg v (Equiv.apply_ofInjective_symm hf i).symm
    rw [eq]
    exact hi.comp _ e.injective

end Abstract


variable {d N J : ℕ} {P A Z : Set (Space d)}

namespace Patch
variable (H : Patch N P A Z)

def select (s : Set (Index d)) := (independent_subset (Steps.mono H) s).choose

theorem select_subset (s : Set (Index d)) : H.select s ⊆ s :=
  (independent_subset (Steps.mono H) s).choose_spec.1

theorem select_span (s : Set (Index d)) :
    Submodule.span ℂ (Steps.mono H '' H.select s) =
      Submodule.span ℂ (Steps.mono H '' s) :=
  (independent_subset (Steps.mono H) s).choose_spec.2.1

theorem select_independent (s : Set (Index d)) :
    LinearIndependent ℂ (fun m : H.select s => Steps.mono H m) :=
  (independent_subset (Steps.mono H) s).choose_spec.2.2

end Patch

/-- Labels are either retained P columns, or translated layer columns. -/
abbrev Row (d J : ℕ) := Index d ⊕ Fin J × Bool × Index d

def grade : Row d J → Fin (J+1)
  | .inl _ => 0
  | .inr p => p.1.succ

namespace Steps

variable (R : Steps d J) (H : Patch N P A Z)

def active (y : Space d) : Set (Row d J) :=
  {r | match r with
    | .inl m => m ∈ H.select (fibre N P y)
    | .inr (j,i) => i ∈ R.added N j y}

def value : Row d J → H.locus → ℂ
  | .inl m => mono H m
  | .inr (j,i) => R.column H j i

def earlier (y : Space d) : Fin (J+1) → Submodule ℂ (H.locus → ℂ) :=
  Fin.cons ⊥ (fun j => R.previous H j.castSucc y)

theorem mem_previous {y : Space d} {r : Row d J} (hr : r ∈ R.active H y)
    {j : Fin (J+1)} (hj : grade r ≤ j) :
    R.value H r ∈ R.previous H j y := by
  rcases r with m | ⟨k,i⟩
  · exact Submodule.mem_sup_left (Submodule.subset_span
      (Set.mem_image_of_mem _ (H.select_subset _ hr)))
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨k,hj,i,hr,rfl⟩)

theorem earlier_mem (y : Space d) (r : R.active H y) (j : Fin (J+1))
    (h : grade r.val < j) : R.value H r.val ∈ R.earlier H y j := by
  cases j using Fin.cases with
  | zero => exact (Fin.not_lt_zero _ h).elim
  | succ k =>
    rw [earlier,Fin.cons_succ]
    exact R.mem_previous H r.property (by
      change (grade r.val).val < k.val + 1 at h
      exact Nat.le_of_lt_succ h)

theorem initial_span (y : Space d) :
    initial H y = Submodule.span ℂ (mono H '' H.select (fibre N P y)) :=
  (H.select_span _).symm

theorem previous_span (y : Space d) (j : Fin (J+1)) :
    R.previous H j y = Submodule.span ℂ
      (R.value H '' {r ∈ R.active H y | grade r ≤ j}) := by
  refine le_antisymm (sup_le ?_ ?_) (Submodule.span_le.mpr ?_)
  · rw [initial_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨m,hm,rfl⟩
    exact ⟨.inl m,⟨hm,Fin.zero_le _⟩,rfl⟩
  · refine Submodule.span_mono ?_
    rintro _ ⟨k,hk,i,hi,rfl⟩
    exact ⟨.inr (k,i),⟨hi,hk⟩,rfl⟩
  · rintro _ ⟨r,⟨hr,hj⟩,rfl⟩
    exact R.mem_previous H hr hj

theorem final_span (y : Space d) :
    R.previous H (Fin.last J) y = Submodule.span ℂ (R.value H '' R.active H y) := by
  rw [previous_span]
  simp [Fin.le_last]


theorem active_independent (y : Space d)
    (hi : ∀ j : Fin J, LinearIndependent ℂ (fun i : R.added N j y =>
      (R.previous H j.castSucc y).mkQ (R.column H j i))) :
    LinearIndependent ℂ (fun r : R.active H y => R.value H r.val) := by
  refine independent_by_grade (fun r : R.active H y => grade r.val) _ (R.earlier H y)
    (R.earlier_mem H y) ?_
  intro j
  cases j using Fin.cases with
  | zero =>
    rw [earlier,Fin.cons_zero]
    have h0 := (H.select_independent (fibre N P y)).map'
      (⊥ : Submodule ℂ (H.locus → ℂ)).mkQ (by rw [Submodule.ker_mkQ])
    let T := {r : R.active H y | grade r.val = 0}
    have hex (r : T) : ∃ m : H.select (fibre N P y), r.val.val = .inl m.val := by
      rcases r with ⟨⟨m|⟨k,i⟩,hr⟩,hg⟩
      · exact ⟨⟨m,hr⟩,rfl⟩
      · exact (Fin.succ_ne_zero k hg).elim
    choose g hg using hex
    have hg' : Function.Injective g := fun a b he =>
      Subtype.ext (Subtype.ext (by rw [hg a,hg b,he]))
    convert h0.comp _ hg' using 1
    funext r
    simp only [Function.comp_apply, hg r, value]
  | succ k =>
    rw [earlier,Fin.cons_succ]
    let T := {r : R.active H y | grade r.val = k.succ}
    have hex (r : T) : ∃ i : R.added N k y, r.val.val = .inr (k,i.val) := by
      rcases r with ⟨⟨m|⟨l,i⟩,hr⟩,hg⟩
      · exact (Fin.succ_ne_zero k (Eq.symm hg)).elim
      · have : l = k := Fin.succ_injective _ hg
        subst l
        exact ⟨⟨i,hr⟩,rfl⟩
    choose g hg using hex
    have hg' : Function.Injective g := fun a b he =>
      Subtype.ext (Subtype.ext (by rw [hg a,hg b,he]))
    convert (hi k).comp _ hg' using 1
    funext r
    simp only [Function.comp_apply, hg r, value]

end Steps
end RieszBases.Criterion
