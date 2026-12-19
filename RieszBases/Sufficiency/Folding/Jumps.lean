module

public import RieszBases.Sufficiency.Folding.Sheets

@[expose] public section

/-!
# Signed jumps on a half-open circle

A step set is determined by the comparisons against finitely many
cuts. It admits a normalized representation using only nonzero jumps,
including the jump across the origin.
-/

open Finset Set MeasureTheory

noncomputable section
namespace RieszBases.Folding

def cuts (s : Finset U) (t : U) := s.filter (· ≤ t)
def before (s : Finset U) (t : U) := s.filter (· < t)

def diff (s : Finset U) (f : Finset U → ℤ) (p : U) :=
  f (cuts s p) - f (before s p)

theorem sum_diff (s : Finset U) (f : Finset U → ℤ) :
    ∑ p ∈ s, diff s f p = f s - f ∅ := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s h ih =>
    have hn : a ∉ s := fun ha => (lt_irrefl a) (h a ha)
    have h₁ : cuts (insert a s) a = insert a s := by
      exact Finset.filter_eq_self.mpr fun p hp => by
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact le_rfl
        · exact (h p hp).le
    have h₂ : before (insert a s) a = s := by
      simp only [before, Finset.filter_insert, lt_self_iff_false, ite_false]
      exact Finset.filter_eq_self.mpr h
    have h₃ (p : U) (hp : p ∈ s) : diff (insert a s) f p = diff s f p := by
      simp [diff, cuts, before, Finset.filter_insert, (h p hp).not_ge, (h p hp).not_gt]
    rw [Finset.sum_insert hn, Finset.sum_congr rfl h₃, ih, diff, h₁, h₂]
    ring

theorem sum_diff_cuts (s : Finset U) (f : Finset U → ℤ) (t : U) :
    ∑ p ∈ cuts s t, diff s f p = f (cuts s t) - f ∅ := by
  rw [← sum_diff (cuts s t)]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpt : p ≤ t := (Finset.mem_filter.mp hp).2
  have he : cuts (cuts s t) p = cuts s p := by
    ext x; simp [cuts]; grind
  have he' : before (cuts s t) p = before s p := by
    ext x; simp [cuts, before]; grind
  simp [diff, he, he']

open scoped Classical in
def bit (P : Prop) : ℤ := if P then 1 else 0

@[simp] theorem bit_eq_one {P : Prop} : bit P = 1 ↔ P := by
  classical
  by_cases h : P <;> simp [bit,h]

@[simp] theorem bit_eq_zero {P : Prop} : bit P = 0 ↔ ¬ P := by
  classical
  by_cases h : P <;> simp [bit,h]

theorem bit_bounds (P : Prop) : 0 ≤ bit P ∧ bit P ≤ 1 := by
  unfold bit
  split <;> omega

/-- A normalized endpoint representation of a step set. -/
structure Jumps (S : Set U) where
  pts : Finset U
  c : U → ℤ
  b : ℤ
  sign : ∀ p ∈ pts, |c p| = 1
  total : ∑ p ∈ pts, c p = 0
  eval : ∀ t, bit (t ∈ S) = b + ∑ p ∈ cuts pts t, c p

def normalize {S : Set U} (s : Finset U) (f : Finset U → ℤ)
    (h : ∀ t, bit (t ∈ S) = f (cuts s t))
    (hf : ∀ u, 0 ≤ f u ∧ f u ≤ 1) (h0 : f s = f ∅) : Jumps S where
  pts := s.filter (fun p => diff s f p ≠ 0)
  c := diff s f
  b := f ∅
  sign := by
    intro p hp
    have hn := (Finset.mem_filter.mp hp).2
    have := hf (cuts s p)
    have := hf (before s p)
    unfold diff at *
    rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega
  total := by
    rw [Finset.sum_filter_of_ne (fun i _ h => h), sum_diff, h0, sub_self]
  eval := by
    intro t
    have eq : cuts (s.filter (fun p => diff s f p ≠ 0)) t =
        (cuts s t).filter (fun p => diff s f p ≠ 0) := by
      ext p; simp [cuts, and_comm, and_assoc]
    rw [eq, Finset.sum_filter_of_ne (fun i _ h => h), sum_diff_cuts, h]
    ring


/-- Membership of a point in a step set can be read from finitely
many comparisons against thresholds. -/
def IsStep (S : Set U) : Prop :=
  ∃ s : Finset U, ∀ t u, cuts s t = cuts s u → (t ∈ S ↔ u ∈ S)

theorem cuts_mono {a b : Finset U} (h : a ⊆ b) {t u : U}
    (e : cuts b t = cuts b u) : cuts a t = cuts a u := by
  ext p
  have he := Finset.ext_iff.mp e p
  simp only [cuts, Finset.mem_filter] at *
  grind

theorem IsStep.jumps {S : Set U} (h : IsStep S) : Nonempty (Jumps S) := by
  classical
  obtain ⟨s,hs⟩ := h
  let z : U := ⟨0, le_rfl, zero_lt_one⟩
  let r := insert z s
  let f := fun u => bit (∃ t ∈ S, cuts r t = if u = ∅ then r else u)
  have he (t : U) : bit (t ∈ S) = f (cuts r t) := by
    have hz : z ∈ cuts r t :=
      Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, t.property.1⟩
    unfold f
    rw [ite_eq_right (Finset.nonempty_iff_ne_empty.mp ⟨z,hz⟩)]
    congr 1
    exact propext ⟨fun ht => ⟨t,ht,rfl⟩, by
      rintro ⟨u,hu,he⟩
      exact (hs u t (cuts_mono (Finset.subset_insert _ _) he)).mp hu⟩
  exact ⟨normalize r f he (fun _ => bit_bounds _) (by simp [f])⟩

theorem Jumps.step {S : Set U} (h : Jumps S) : IsStep S := by
  refine ⟨h.pts, fun t u ht => ?_⟩
  rw [← bit_eq_one (P := t ∈ S), h.eval, ht, ← h.eval, bit_eq_one]

theorem Jumps.measurable {S : Set U} (h : Jumps S) : MeasurableSet S := by
  have he : S = {t | h.b + ∑ p ∈ h.pts, (if p ≤ t then h.c p else 0) = 1} := by
    ext t
    rw [← bit_eq_one (P := t ∈ S), h.eval, cuts, Finset.sum_filter]
    rfl
  rw [he]
  refine measurableSet_eq_fun (measurable_const.add ?_) measurable_const
  exact Finset.measurable_fun_sum _ fun p _ =>
    Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const

theorem IsStep.measurable {S : Set U} (h : IsStep S) : MeasurableSet S :=
  h.jumps.some.measurable

end RieszBases.Folding
