module

public import RieszBases.Sufficiency.Enlargement.Staircase

@[expose] public section

/-!
# Testing one enlarged box

The cap displacements will be chosen later. The apices and the open set
where the caps may be raised are fixed once the compact reached piece is
known.
-/

open Filter Topology MeasureTheory Set
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision.Tile

open Criterion Relations Cuts

variable {d : ℕ} {P : Set (Space d)} {B : Normal P} {T : Tile d}

structure Guard (B : Normal P) (T : Tile d) where
  A : Side d → B.D → Finset (Space d)
  sound : ∀ e (n : B.D), ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x : Space d,
    T.cap e < height e x → (T.cutAt e n (A e n) r).accepts x → ⟪(n:Space d),x⟫ < 1

namespace Guard

variable (G : Guard B T)

def patch : Set (Space d) :=
  {x | ∀ e, ∀ n : B.D, height e x < T.cap e ∨ raisedStrict e n (G.A e n) x}

theorem open_patch : IsOpen G.patch := by
  refine isOpen_iff_mem_nhds.mpr ?_
  intro x hx
  change ∀ᶠ y in 𝓝 x, ∀ e, ∀ n : B.D, height e y < T.cap e ∨ raisedStrict e n (G.A e n) y
  rw [eventually_all]
  intro e
  rw [eventually_all]
  intro n
  rcases hx e n with h | h
  · exact ((height_continuous _).continuousAt.eventually_lt continuousAt_const h).mono
      fun _ hy => Or.inl hy
  filter_upwards [(open_raisedStrict _ _ _).mem_nhds h] with y hy using Or.inr hy

open scoped Classical in
def tests (r : ℝ) : Finset (Cut d) :=
  Finset.univ.image fun en : Side d × B.D => T.cutAt en.1 en.2 (G.A en.1 en.2) r

open scoped Classical in
theorem mem_tests (e : Side d) (n : B.D) (r : ℝ) :
    T.cutAt e n (G.A e n) r ∈ G.tests r :=
  Finset.mem_image.mpr ⟨(e,n),Finset.mem_univ _,rfl⟩

theorem tests_card (r : ℝ) : (G.tests r).card ≤ 2*d*B.D.card := by
  classical
  unfold tests
  refine Finset.card_image_le.trans ?_
  simp [Side, mul_comm 2]

def count : ℕ := ∑ en : Side d × B.D, (G.A en.1 en.2).card

theorem width_count {r : ℝ} {c : Cut d} (hc : c ∈ G.tests r) :
    c.ω = r ∧ c.apices.card ≤ G.count := by
  classical
  obtain ⟨⟨e,n⟩,_,rfl⟩ := Finset.mem_image.mp hc
  exact ⟨rfl, Finset.single_le_sum (f := fun en : Side d × B.D => (G.A en.1 en.2).card)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (e,n))⟩

theorem subset_region {r : ℝ} (hr : 0 ≤ r) : T.carrier ⊆ region (G.tests r) := by
  classical
  intro x hx c hc
  obtain ⟨⟨e,n⟩,_,rfl⟩ := Finset.mem_image.mp hc
  exact (T.cutAt_accepts _ _ _ hr _).mpr (Or.inl (T.carrier_iff.mp hx e))

theorem region_subset {r : ℝ} (hr : 0 ≤ r) : region (G.tests r) ⊆ T.swell r := by
  intro x hx
  refine (T.swell_iff _).mpr fun e => ?_
  let n : B.D := ⟨dir e.1, B.axes e.1⟩
  have he := (T.cutAt_accepts _ _ _ hr _).mp (hx _ (G.mem_tests e n r))
  exact he.elim (fun h => h.trans (le_add_of_nonneg_right hr)) And.left

theorem compact_region {r : ℝ} (hr : 0 ≤ r) : IsCompact (region (G.tests r)) :=
  (T.swell_compact r).of_isClosed_subset (closed_region _ fun _ hc =>
    (G.width_count hc).1.symm ▸ hr) (G.region_subset hr)

theorem step {r : ℝ} (hr : 0 ≤ r) : BoxStep (region (G.tests r)) := by
  have hh := step_region (F := G.tests r) (fun _ hc => (G.width_count hc).1.symm ▸ hr)
    (T.swell_step r)
  rwa [Set.inter_eq_self_of_subset_right (G.region_subset hr)] at hh

theorem exterior : ∀ᶠ r in 𝓝[>] (0:ℝ), region (G.tests r) \ P = T.carrier \ P := by
  have hh := eventually_all.mpr fun e => eventually_all.mpr fun n => G.sound e n
  filter_upwards [hh,self_mem_nhdsWithin] with r h hr
  apply Subset.antisymm
  · rintro x ⟨hx,hp⟩
    refine ⟨T.carrier_iff.mpr fun e => ?_,hp⟩
    by_contra! he
    apply hp
    exact (B.mem _).mpr fun n hn =>
      (h e ⟨n,hn⟩ x he (hx _ (G.mem_tests e ⟨n,hn⟩ _))).le
  exact fun _ hx => ⟨G.subset_region (le_of_lt (show 0 < r from hr)) hx.1,hx.2⟩

theorem inside_region {r : ℝ} (hr : 0 ≤ r) {x : Space d} (hx : x ∈ G.patch)
    (hc : ∀ e, height e x < T.cap e + r) :
    x ∈ interior (region (G.tests r)) := by
  classical
  rw [mem_interior_iff_mem_nhds]
  have h : ∀ᶠ y in 𝓝 x, ∀ e, height e y < T.cap e + r :=
    eventually_all.mpr fun e =>
      (height_continuous e).continuousAt.eventually_lt continuousAt_const (hc e)
  filter_upwards [h,G.open_patch.mem_nhds hx] with y hy hy'
  intro c hc
  obtain ⟨⟨e,n⟩,_,rfl⟩ := Finset.mem_image.mp hc
  apply (T.cutAt_accepts _ _ _ hr _).mpr
  rcases hy' e n with h₀ | ⟨a,ha,h₀⟩
  · exact Or.inl h₀.le
  exact Or.inr ⟨(hy e).le, a,ha,fun i hi => (h₀ i hi).le⟩

end Guard

theorem guard_exists (T : Tile d) (B : Normal P)
    {K : Set (Space d)} (hc : IsCompact K) (hk : K ⊆ interior P) (ht : K ⊆ T.carrier) :
    ∃ G : Guard B T, K ⊆ G.patch := by
  classical
  choose A ha hb using fun (e : Side d) (n : B.D) => T.staircase B e n.2 hc hk
  refine ⟨⟨A,hb⟩, ?_⟩
  intro x hx e n
  rcases (T.carrier_iff.mp (ht hx) e).lt_or_eq with h | h
  · exact Or.inl h
  exact Or.inr (ha e n x hx h)

end RieszBases.Construction.Subdivision.Tile
