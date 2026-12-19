module

public import RieszBases.Necessity.Cutoff.Null
public import RieszBases.Necessity.Cutoff.Small

@[expose] public section

/-!
# Relative nullity and transverse products

A relative null sequence lies in one Hilbert closure of a gauge ball and
vanishes on a fixed set of tests. Each compatible spectral coordinate
acts by its bounded interval and singleton projections on these sequences.
-/

open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Cutoff

structure Relative (H X K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  p : CircleCut.Pairing X K
  ι : X →ₗ[ℂ] H
  bound : ∀ x, ‖ι x‖ ≤ gauge p x
  tests : Set (H →L[ℂ] H)

namespace Relative

variable {H J A X K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace A] [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  (r : Relative H X K)

def Null (x : ℕ → H) : Prop :=
  (∃ M, ∀ n, x n ∈ ball r.p r.ι M) ∧
  ∀ L ∈ r.tests, Tendsto (fun n => L (x n)) atTop (𝓝 0)

def Preserves (U : H →L[ℂ] H) : Prop :=
  ∀ x, r.Null x → r.Null (fun n => U (x n))

structure Compatible (d : Model H J A) where
  orbit : Orbit r.p r.ι d
  test : ∀ L ∈ r.tests, ∃ q : Test r.p r.ι d, q.L = L ∧
    ∀ s, ∃ L' ∈ r.tests, ∀ x, ‖L (d.flow s x)‖ = ‖L' x‖

variable {r} {U V : H →L[ℂ] H} {x y : ℕ → H} {d : Model H J A}

theorem Null.sub (hx : r.Null x) (hy : r.Null y) : r.Null (fun n => x n - y n) := by
  obtain ⟨⟨M, hM⟩, h⟩ := hx
  obtain ⟨⟨N, hN⟩, h'⟩ := hy
  exact ⟨⟨M+N, fun n => ball_sub (hM n) (hN n)⟩, fun L hL =>
    by simpa using (h L hL).sub (h' L hL)⟩

theorem Null.smul (hx : r.Null x) (c : ℂ) : r.Null (fun n => c • x n) := by
  obtain ⟨⟨M, hM⟩, h⟩ := hx
  refine ⟨⟨‖c‖*M, fun n => ?_⟩, fun L hL => by simpa using (h L hL).const_smul c⟩
  refine map_mem_closure (continuous_const.smul continuous_id) (hM n) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨c • y, by simpa only [Set.mem_setOf_eq, gauge_smul] using
    mul_le_mul_of_nonneg_left (show gauge r.p y ≤ M from hy) (norm_nonneg c), map_smul _ _ _⟩

theorem Null.add (hx : r.Null x) (hy : r.Null y) : r.Null (fun n => x n + y n) := by
  simpa using hx.sub (hy.smul (-1))

theorem Preserves.mul (hU : r.Preserves U) (hV : r.Preserves V) : r.Preserves (U * V) :=
  fun _ hx => hU _ (hV _ hx)

theorem Preserves.add (hU : r.Preserves U) (hV : r.Preserves V) : r.Preserves (U+V) :=
  fun _ hx => (hU _ hx).add (hV _ hx)

theorem Preserves.sub (hU : r.Preserves U) (hV : r.Preserves V) : r.Preserves (U-V) :=
  fun _ hx => (hU _ hx).sub (hV _ hx)

theorem Preserves.smul (hU : r.Preserves U) (c : ℂ) : r.Preserves (c • U) :=
  fun _ hx => (hU _ hx).smul c

theorem Preserves.one : r.Preserves 1 := fun _ h => h

theorem Compatible.vanishes (h : r.Compatible d) (hx : r.Null x)
    {L : H →L[ℂ] H} (hL : L ∈ r.tests) :
    ∃ q : Test r.p r.ι d, q.L = L ∧ q.Vanishes x := by
  obtain ⟨q, hq, hv⟩ := h.test L hL
  refine ⟨q, hq, fun t => ?_⟩
  obtain ⟨L', hL', ht⟩ := hv t
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [hq, ht]
  exact tendsto_zero_iff_norm_tendsto_zero.mp (hx.2 L' hL')


theorem Compatible.flow (h : r.Compatible d) (t : ℝ) : r.Preserves (d.flow t) := by
  intro x hx
  obtain ⟨M, hM⟩ := hx.1
  refine ⟨⟨M, fun n => h.orbit.flow_ball _ (hM n)⟩, fun L hL => ?_⟩
  obtain ⟨q, rfl, hv⟩ := h.vanishes hx hL
  exact hv t

theorem Compatible.singleton (h : r.Compatible d) (a : ℝ) :
    r.Preserves (d.proj (measurableSet_singleton a)) := by
  intro x hx
  obtain ⟨M, hM⟩ := hx.1
  refine ⟨⟨8*M, fun n => h.orbit.cutoff_singleton a _ (hM n)⟩, fun L hL => ?_⟩
  obtain ⟨q, rfl, hv⟩ := h.vanishes hx hL
  exact q.singleton_vanish hM hv r.bound h.orbit a

variable [CompleteSpace H] [∀ j, SFinite (d.μ j)]

theorem Compatible.Ico (h : r.Compatible d) {a b : ℝ} (hab : a ≤ b) :
    r.Preserves (d.proj (measurableSet_Ico (a := a) (b := b))) := by
  intro x hx
  obtain ⟨M, hM⟩ := hx.1
  refine ⟨⟨8*M, fun n => h.orbit.cutoff_Ico hab _ (hM n)⟩, fun L hL => ?_⟩
  obtain ⟨q, rfl, hv⟩ := h.vanishes hx hL
  exact q.Ico_vanish hM hv r.bound h.orbit hab

theorem Compatible.Icc (h : r.Compatible d) {a b : ℝ} (hab : a ≤ b) :
    r.Preserves (d.proj (measurableSet_Icc (a := a) (b := b))) := by
  suffices d.proj (measurableSet_Icc (a := a) (b := b)) =
      d.proj (measurableSet_Ico (a := a) (b := b)) + d.proj (measurableSet_singleton b) from
    this.symm ▸ ((h.Ico hab).add (h.singleton b))
  ext1 u
  rw [ContinuousLinearMap.add_apply]
  refine Model.Acts.unique (d.proj_acts _ _) (((d.proj_acts _ _).add (d.proj_acts _ _)).congr ?_)
  intro t
  simp only [Set.indicator, Set.mem_Icc, Set.mem_Ico, Set.mem_singleton_iff, Pi.one_apply]
  split_ifs <;> simp_all <;> grind

theorem Compatible.Ioo (h : r.Compatible d) {a b : ℝ} (hab : a < b) :
    r.Preserves (d.proj (measurableSet_Ioo (a := a) (b := b))) := by
  suffices d.proj (measurableSet_Ioo (a := a) (b := b)) =
      d.proj (measurableSet_Ico (a := a) (b := b)) - d.proj (measurableSet_singleton a) from
    this.symm ▸ ((h.Ico hab.le).sub (h.singleton a))
  ext1 u
  rw [ContinuousLinearMap.sub_apply]
  refine Model.Acts.unique (d.proj_acts _ _) (((d.proj_acts _ _).sub (d.proj_acts _ _)).congr ?_)
  intro t
  simp only [Set.indicator, Set.mem_Ioo, Set.mem_Ico, Set.mem_singleton_iff, Pi.one_apply]
  split_ifs <;> simp_all <;> grind

theorem Compatible.Ioc (h : r.Compatible d) {a b : ℝ} (hab : a ≤ b) :
    r.Preserves (d.proj (measurableSet_Ioc (a := a) (b := b))) := by
  suffices d.proj (measurableSet_Ioc (a := a) (b := b)) =
      d.proj (measurableSet_Icc (a := a) (b := b)) - d.proj (measurableSet_singleton a) from
    this.symm ▸ ((h.Icc hab).sub (h.singleton a))
  ext1 u
  rw [ContinuousLinearMap.sub_apply]
  refine Model.Acts.unique (d.proj_acts _ _) (((d.proj_acts _ _).sub (d.proj_acts _ _)).congr ?_)
  intro t
  simp only [Set.indicator, Set.mem_Ioc, Set.mem_Icc, Set.mem_singleton_iff, Pi.one_apply]
  split_ifs <;> simp_all <;> grind

open Cancellation

variable {M : StarSubalgebra ℂ (H →L[ℂ] H)} {Ω : H}

theorem Preserves.small {Q Q' : H →L[ℂ] H} (h : r.Preserves U)
    (hQ : ∀ x, r.Null x → Tendsto (fun n => Q (x n)) atTop (𝓝 0))
    (hQ' : ∀ S : ℕ → H →L[ℂ] H, (∀ n, S n ∈ M) → RowBound S →
      r.Null (fun n => Q' (S n Ω))) :
    Cancellation.Small M Ω (Q * U * Q') := by
  intro S hm hs
  exact hQ _ (h _ (hQ' S hm hs))

end Relative

end RieszBases.Cutoff
