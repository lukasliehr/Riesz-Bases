module

public import RieszBases.Sufficiency.Subdivision.Run

@[expose] public section

/-!
# Diameter budget in codimension at least two

A mesh of order h along r retained coordinates has at most
area / h^r boxes. Its cost is bounded by a fixed multiple of h whenever
r+1 ≤ d−1. Codimension-one pieces are charged to the graph list instead.
-/

open Filter Topology MeasureTheory Set Metric
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision

open Criterion Relations

variable {d : ℕ} {P : Set (Space d)} {B : Normal P} {T : Parent B}
  {A : Finset (Plane d)} {M h : ℝ} {p : Space d}
  {s : Finset (Placed T M)} {U : Tile d}

def diamConst (d : ℕ) (M : ℝ) := (d+1 : ℝ) * (4 * M ^ d)

theorem diamConst_pos (d : ℕ) (hM : 4 ≤ M) : 0 < diamConst d M := by
  have hm : 0 < M := by linarith
  unfold diamConst
  positivity

namespace Form

variable (f : Form s A p U h)

theorem item_diam (i : Fin f.count) :
    diam (f.item i).carrier ≤ diamConst d M * h := by
  let R := f.entry i
  have hm : 0 < M := by linarith [f.large]
  have hh := f.pos
  have he (x) (hx : x ∈ R.tile.carrier) : Near (2 * (M^d*h)) x R.p :=
    fun k => (R.outer _ hx _).trans
      (mul_le_mul_of_nonneg_left (radius_le f.large f.pos.le k) zero_le_two)
  exact (R.tile.diam_bound (by positivity) he).trans_eq (by unfold diamConst; ring)

theorem within {r : ℝ} (hr : diamConst d M * h < r) : f.stock.batch.Within r := by
  intro X hx
  obtain ⟨i,rfl⟩ := f.stock_mem.mp hx
  exact (f.item_diam i).trans_lt hr

include f in
theorem total_small (hh : h ≤ 1) (hc : (chart A).keep.card < d - 1) :
    (f.count:ℝ) * (diamConst d M * h) ^ (d-1) ≤
      diamConst d M ^ (d-1) * U.area (chart A).keep * h := by
  have hcard : (f.count:ℝ) * h ^ (chart A).keep.card ≤ U.area (chart A).keep :=
    f.mesh.card_bound f.pos.le fun i _ =>
      by linarith [le_radius f.large f.pos.le i, f.pos]
  have hc' := pow_le_pow_of_le_one f.pos.le hh (show (chart A).keep.card + 1 ≤ d-1 from hc)
  have hk := diamConst_pos d f.large
  have hp := f.pos
  rw [pow_succ] at hc'
  calc
    _ = diamConst d M ^ (d-1) * ((f.count:ℝ) * h ^ (d-1)) := by rw [mul_pow]; ring
    _ ≤ diamConst d M ^ (d-1) * ((f.count:ℝ) * (h ^ (chart A).keep.card * h)) := by gcongr
    _ ≤ _ := by
      rw [← mul_assoc (f.count:ℝ), ← mul_assoc]
      gcongr

theorem budget (hh : h ≤ 1) : f.stock.batch.budget ≤
    diamConst d M ^ (d-1) * U.area (chart A).keep * h := by
  have hk := diamConst_pos d f.large
  have hu := U.area_pos (chart A).keep
  have hp := f.pos
  change f.batch.budget ≤ _
  by_cases hc : (chart A).keep.card < d - 1
  · rw [batch,ite_eq_left hc]
    refine le_trans ?_ (f.total_small hh hc)
    change (f.run.map Tile.size).sum ≤ _
    rw [run,List.map_ofFn,List.sum_ofFn]
    calc
      _ ≤ ∑ _i : Fin f.count, (diamConst d M * h) ^ (d-1) :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ diam_nonneg (f.item_diam i) _
      _ = _ := by simp
  rw [batch,ite_eq_right hc]
  change (0:ℝ) ≤ _
  positivity

end Form

/-- Order-small parameters for a whole mesh cell. -/
theorem exists_form (c : Cell s A p U) (ha : T.Relevant A) (hM : 4 ≤ M)
    (hs : (chart A).scale ≤ M) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ (h : ℝ) (f : Form s A p U h), f.stock.batch.Within r ∧ f.stock.batch.budget < δ := by
  have ht (a : ℝ) : Tendsto (fun h : ℝ => a*h) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun x : ℝ => a*x := by fun_prop
    simpa using! (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have he : ∀ᶠ h : ℝ in 𝓝[>] 0, Ready s A p U h ∧ h ≤ 1 ∧ diamConst d M * h < r ∧
      diamConst d M ^ (d-1) * U.area (chart A).keep * h < δ := by
    filter_upwards [eventually_ready c hM,(gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
      (ht (diamConst d M)).eventually (gt_mem_nhds hr),
      (ht (diamConst d M ^ (d-1) * U.area (chart A).keep)).eventually (gt_mem_nhds hδ)]
      with h h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂.le,h₃,h₄⟩
  obtain ⟨h,h₁,h₂,h₃,h₄⟩ := he.exists
  let f : Form s A p U h := ⟨h₁,hM,hs,ha,(h₁.mesh hM).some⟩
  exact ⟨h,f,f.within h₃,(f.budget h₂).trans_lt h₄⟩

end RieszBases.Construction.Subdivision
