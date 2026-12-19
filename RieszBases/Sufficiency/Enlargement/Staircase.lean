module

public import RieszBases.Sufficiency.Enlargement.Faces

@[expose] public section

/-!
# Finite staircases on a reached side

Choose a compact set of points of a side lying in the interior of P.
Small coordinate perturbations of those points still lie in P.
A finite open cover by signed quadrants then works uniformly for all
sufficiently small subsequent enlargement widths.
-/

open Filter Topology MeasureTheory Set
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision

open Criterion Relations Cuts

variable {d : ℕ} {P : Set (Space d)} {x : Space d}

def slope (n : Space d) (i : Fin d) : Bool := decide (0 ≤ n i)

def orient (e : Side d) (n : Space d) (i : Fin d) : Bool :=
  if i = e.1 then e.2 else slope n i

theorem inner_mono_slope {n x y : Space d}
    (h : ∀ i, signed (slope n i) (x i) ≤ signed (slope n i) (y i)) :
    ⟪n,x⟫ ≤ ⟪n,y⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := h i
  by_cases hn : 0 ≤ n i
  · simp [slope, signed, hn] at hi
    exact mul_le_mul_of_nonneg_right hi hn
  · simp [slope, signed, hn] at hi
    exact mul_le_mul_of_nonpos_right hi (not_le.mp hn).le

def raisedStrict (e : Side d) (n : Space d) (A : Finset (Space d)) (x : Space d) :=
  ∃ a ∈ A, ∀ i, i ≠ e.1 → signed (slope n i) (x i) < a i

theorem open_raisedStrict (e : Side d) (n : Space d) (A : Finset (Space d)) :
    IsOpen {x | raisedStrict e n A x} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨a,ha,h⟩
  have he : ∀ᶠ y in 𝓝 x, ∀ i, i ≠ e.1 → signed (slope n i) (y i) < a i := by
    rw [eventually_all]
    intro i
    by_cases hi : i = e.1
    · exact Eventually.of_forall fun _ h' => (h' hi).elim
    exact ((continuous_signed _ _).continuousAt.eventually_lt continuousAt_const
      (h _ hi)).mono fun _ hy _ => hy
  exact he.mono fun y hy => ⟨a,ha,hy⟩

private def ahead (n x : Space d) (r : ℝ) : Space d :=
  WithLp.toLp 2 fun i => x i + signed (slope n i) r

private theorem ahead_continuous (n : Space d) :
    Continuous (fun p : ℝ × Space d => ahead n p.2 p.1) := by
  apply (PiLp.continuous_toLp 2 _).comp
  refine continuous_pi fun i => ?_
  change Continuous fun p : ℝ × Space d => p.2 i + signed (slope n i) p.1
  cases h : slope n i <;> simp [signed] <;> fun_prop

private theorem ahead_zero (n x : Space d) : ahead n x 0 = x := by
  ext i
  simp [ahead, signed]

private def apex (n : Space d) (r : ℝ) (x : Space d) : Space d :=
  WithLp.toLp 2 fun i => signed (slope n i) (x i) + r

private theorem ahead_eq (n x : Space d) (r : ℝ) (i : Fin d) :
    signed (slope n i) (ahead n x r i) = apex n r x i := by
  simp only [apex, ahead, PiLp.toLp_apply, signed]
  split <;> ring

private theorem apex_cover (e : Side d) (n : Space d) {L : Set (Space d)}
    (hL : IsCompact L) {r : ℝ} (hr : 0 < r) :
    ∃ A : Finset (Space d), (∀ a ∈ A, ∃ y ∈ L, a = apex n r y) ∧
      ∀ x ∈ L, raisedStrict e n A x := by
  classical
  let U (y : L) := {x | raisedStrict e n {apex n r y} x}
  have h : L ⊆ ⋃ y : L, U y := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x,hx⟩, apex n r x, Finset.mem_singleton_self _, ?_⟩
    exact fun i _ => lt_add_of_pos_right _ hr
  obtain ⟨s,hs⟩ := hL.elim_finite_subcover U (fun _ => open_raisedStrict _ _ _) h
  refine ⟨s.image (fun (y : L) => apex n r y), ?_, ?_⟩
  · intro a ha
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨y,y.2,rfl⟩
  intro x hx
  obtain ⟨y, hy, a, ha, he⟩ := mem_iUnion₂.mp (hs hx)
  exact ⟨a, Finset.mem_image.mpr ⟨y, hy, (Finset.mem_singleton.mp ha).symm⟩, he⟩


def Tile.cutAt (T : Tile d) (e : Side d) (n : Space d) (A : Finset (Space d)) (r : ℝ) :
    Cut d := ⟨e.1, orient e n, T.cap e, r, A⟩

theorem Tile.cutAt_accepts (T : Tile d) (e : Side d) (n : Space d)
    (A : Finset (Space d)) {r : ℝ} (hr : 0 ≤ r) (x : Space d) :
    (T.cutAt e n A r).accepts x ↔ height e x ≤ T.cap e ∨
      (height e x ≤ T.cap e + r ∧
        ∃ a ∈ A, ∀ i, i ≠ e.1 → signed (slope n i) (x i) ≤ a i) := by
  rw [accepts_iff _ hr]
  simp only [cutAt, orient, ite_eq_left rfl, height]
  apply or_congr Iff.rfl
  apply and_congr Iff.rfl
  apply exists_congr
  intro a
  apply and_congr Iff.rfl
  apply forall_congr'
  intro i
  exact forall_congr' fun hi => by rw [ite_eq_right hi]

private theorem coordinate_compare (e : Side d) {x y : Space d} {r : ℝ}
    (h : height e y < height e x) (h' : height e x ≤ height e y + r)
    (s : Bool) : signed s (x e.1) ≤ signed s (y e.1) + r := by
  rcases e with ⟨i,t⟩
  cases s <;> cases t <;> simp [height, signed] at h h' ⊢ <;> linarith

theorem Tile.staircase (T : Tile d) (B : Normal P) (e : Side d)
    {n : Space d} (hn : n ∈ B.D) {K : Set (Space d)} (hc : IsCompact K)
    (hk : K ⊆ interior P) :
    ∃ A : Finset (Space d),
      (∀ y ∈ K, height e y = T.cap e → raisedStrict e n A y) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x : Space d, T.cap e < height e x →
        (T.cutAt e n A r).accepts x → ⟪n,x⟫ < 1 := by
  have he : ∀ᶠ r in 𝓝 (0:ℝ), ∀ y ∈ K, ahead n y r ∈ interior P := by
    refine hc.eventually_forall_of_forall_eventually ?_
    intro y hy
    refine ((ahead_continuous n).tendsto (0,y)).eventually ?_
    exact isOpen_interior.mem_nhds (by simpa only [ahead_zero] using hk hy)
  obtain ⟨s, hs, hs'⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (a := 0) (s := Ioi (0 : ℝ)))).exists
  have hL : IsCompact (K ∩ {y | height e y = T.cap e}) :=
    hc.inter_right (isClosed_eq (height_continuous e) continuous_const)
  obtain ⟨A,hA,hcover⟩ := apex_cover e n hL (show 0 < s from hs')
  refine ⟨A, fun y hy h => hcover y ⟨hy,h⟩, ?_⟩
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (show 0 < s from hs')).filter_mono
    nhdsWithin_le_nhds] with r hr hsmall
  intro x h hx
  obtain ⟨hu, a, ha, hq⟩ := ((T.cutAt_accepts e n A (le_of_lt (show 0 < r from hr)) x).mp
    hx).resolve_left h.not_ge
  obtain ⟨y, ⟨hy, hcap⟩, rfl⟩ := hA _ ha
  change height e y = T.cap e at hcap
  refine lt_of_le_of_lt (inner_mono_slope (y := ahead n y s) ?_)
    ((B.interior_iff _).mp (hs y hy) n hn)
  intro i
  rw [ahead_eq]
  by_cases hi : i = e.1
  · subst i
    exact coordinate_compare e (hcap.trans_lt h) (by linarith) _
  exact hq _ hi

end RieszBases.Construction.Subdivision
