module

public import RieszBases.Sufficiency.Subdivision.Defs

@[expose] public section

/-!
# Closed coordinate boxes and their relative placement
-/

open Filter Topology MeasureTheory Set Metric
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision

open Criterion Relations Cuts

variable {d : ℕ} {P : Set (Space d)}

theorem box_compact (a b : Fin d → ℝ) : IsCompact (box a b) := by
  let f := WithLp.toLp 2 (V := Fin d → ℝ)
  have he : box a b = f '' Icc a b := by
    ext x
    constructor
    · intro h
      exact ⟨fun i => x i,⟨fun i => (h i).1,fun i => (h i).2⟩,rfl⟩
    · rintro ⟨x,⟨ha,hb⟩,rfl⟩
      exact fun i => ⟨ha i,hb i⟩
  rw [he]
  exact isCompact_Icc.image (PiLp.continuous_toLp 2 _)

theorem box_step (a b : Fin d → ℝ) : BoxStep (box a b) :=
  ⟨(box_compact a b).isBounded,Folding.boxIco a b,(Folding.boxIco_ae_eq_box a b).symm,
    Folding.rectangular_boxIco a b⟩

theorem box_convex (a b : Fin d → ℝ) : Convex ℝ (box a b) := by
  intro x hx y hy c e hc he hce i
  exact convex_Icc (a i) (b i) (hx i) (hy i) hc he hce

theorem mem_interior_box {a b : Fin d → ℝ} (x : Space d) :
    x ∈ interior (box a b) ↔ ∀ i, a i < x i ∧ x i < b i := by
  constructor
  · intro hx i
    have hc : Continuous (fun t : ℝ => x + t • dir i) := by fun_prop
    have he : ∀ᶠ t : ℝ in 𝓝 0, x + t • dir i ∈ box a b :=
      hc.continuousAt.eventually (by simpa using mem_interior_iff_mem_nhds.mp hx)
    have hn : ∀ᶠ t : ℝ in 𝓝 0, x + (-t) • dir i ∈ box a b :=
      (show Tendsto Neg.neg (𝓝 (0:ℝ)) (𝓝 0) by simpa using continuous_neg.tendsto (0:ℝ)).eventually he
    obtain ⟨r,hr,hr'⟩ := (((he.and hn).filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (a := 0) (s := Ioi (0 : ℝ)))).exists
    have h₁ := (hr.1 i).2
    have h₂ := (hr.2 i).1
    have hp : 0 < r := hr'
    simp [dir] at h₁ h₂
    constructor <;> linarith
  · intro h
    rw [mem_interior_iff_mem_nhds]
    have he : ∀ᶠ y in 𝓝 x, ∀ i, a i < y i ∧ y i < b i :=
      eventually_all.mpr fun i => (PiLp.continuous_apply 2 _ i).continuousAt.eventually
        (Ioo_mem_nhds (h i).1 (h i).2)
    exact he.mono fun y hy i => ⟨(hy i).1.le,(hy i).2.le⟩

namespace Tile

variable (T : Tile d)

theorem compact : IsCompact T.carrier := box_compact _ _
theorem closed : IsClosed T.carrier := T.compact.isClosed
theorem convex : Convex ℝ T.carrier := box_convex _ _
theorem bounded : Bornology.IsBounded T.carrier := T.compact.isBounded
theorem boxStep : BoxStep T.carrier := box_step _ _

theorem interior_iff (x : Space d) :
    x ∈ interior T.carrier ↔ ∀ i, T.lo i < x i ∧ x i < T.hi i :=
  mem_interior_box _

def mid : Space d := WithLp.toLp 2 (fun i => (T.lo i + T.hi i)/2)

theorem mid_interior : T.mid ∈ interior T.carrier := by
  rw [T.interior_iff]
  intro i
  change T.lo i < (T.lo i + T.hi i)/2 ∧ (T.lo i + T.hi i)/2 < T.hi i
  constructor <;> linarith [T.lt i]

theorem mid_mem : T.mid ∈ T.carrier := interior_subset T.mid_interior

theorem body : IsConvexBody T.carrier := ⟨T.compact,T.convex,_,T.mid_interior⟩

theorem closure_interior : closure (interior T.carrier) = T.carrier := T.body.closure_interior

theorem ae_interior : interior T.carrier =ᵐ[volume] T.carrier :=
  interior_ae_eq_of_null_frontier (Convex.addHaar_frontier volume T.convex)

theorem size_nonneg : 0 ≤ T.size := pow_nonneg diam_nonneg _

theorem diam_bound {p : Space d} {r : ℝ} (hr : 0 ≤ r) (h : ∀ x ∈ T.carrier, Near r x p) :
    diam T.carrier ≤ (d+1 : ℝ) * (r+r) := by
  refine diam_le_of_forall_dist_le (by positivity) fun x hx y hy => ?_
  exact ((h x hx).trans (h y hy).symm).bound (by positivity)

theorem nests_small (h : (interior (P ∩ T.carrier)).Nonempty) :
    ∃ r : ℝ, 0 < r ∧ ∀ U : Tile d, diam U.carrier < r → T.Nests P U := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  refine ⟨r,hr,fun U hu => ⟨x-U.mid,?_,?_⟩⟩
  · rintro _ ⟨y,hy,rfl⟩
    have he : x-U.mid+y ∈ ball x r := by
      rw [mem_ball,dist_eq_norm,show x - U.mid + y - x = y - U.mid by abel,
        ← dist_eq_norm]
      exact (dist_le_diam_of_mem U.bounded hy U.mid_mem).trans_lt hu
    exact (interior_subset (hb he)).2
  · rintro _ ⟨y,hy,rfl⟩
    have he : x-U.mid+y ∈ ball x r := by
      rw [mem_ball,dist_eq_norm,show x - U.mid + y - x = y - U.mid by abel,
        ← dist_eq_norm]
      exact (dist_le_diam_of_mem U.bounded hy.2 U.mid_mem).trans_lt hu
    exact interior_mono inter_subset_left (hb he)

end Tile

end RieszBases.Construction.Subdivision
