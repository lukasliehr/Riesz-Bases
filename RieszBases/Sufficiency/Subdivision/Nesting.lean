module

public import RieszBases.Sufficiency.Subdivision.Form

@[expose] public section

/-!
# Translating consecutive boxes over the same mesh

The component of the displacement orthogonal to the retained coordinates
is chosen strictly inward on every active constraint. The smaller omitted
half-widths leave room for this adjustment. Inactive constraints remain
strict by the uniform smallness condition.
-/

open Filter Topology MeasureTheory Set Metric
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision

open Criterion Relations

variable {d : ℕ} {P : Set (Space d)} {B : Normal P} {T : Parent B}
  {A : Finset (Plane d)} {M h : ℝ} {p : Space d}
  {s : Finset (Placed T M)} {U : Tile d}

namespace Parent

theorem plane_ne {c : Plane d} (hc : c ∈ T.planes) : c.1 ≠ 0 := by
  rcases (T.mem_planes _).mp hc with ⟨n,hn,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · intro h
    obtain ⟨x,hx,_⟩ := B.clean n hn
    rw [show n = 0 from h,inner_zero_left] at hx
    exact zero_ne_one hx
  · simp [dir]
  · simp [dir]

theorem strict_of_interior {x : Space d} (hx : x ∈ interior T.body)
    {c : Plane d} (hc : c ∈ T.planes) : ⟪c.1,x⟫ < c.2 := by
  have hh : Continuous (fun t : ℝ => x + t • c.1) := by fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝 0, x + t • c.1 ∈ T.body :=
    hh.continuousAt.eventually (by simpa using mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨t,ht,ht'⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (a := 0) (s := Ioi (0 : ℝ)))).exists
  have hm := (T.mem_body _).mp ht c hc
  rw [inner_add_right,real_inner_smul_right] at hm
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos (show 0 < t from ht')
    (real_inner_self_pos.mpr (plane_ne hc)))) hm

theorem inward (hp : T.OpenFace A p) :
    ∃ ξ : Space d, (∀ i ∈ (chart A).keep, ξ i = 0) ∧ ∀ c ∈ A, ⟪c.1,ξ⟫ < 0 := by
  obtain ⟨x,hx⟩ := T.inside
  refine ⟨x-p-(chart A).proj (x-p),fun i hi => ?_,fun c hc => ?_⟩
  · rw [PiLp.sub_apply,(chart A).kept _ _ hi,sub_self]
  · have hm := mem_active.mp (hp.mem.2 hc)
    rw [inner_sub_right,(chart A).mem _ _ hc,sub_zero,inner_sub_right,hm.2]
    exact sub_neg.mpr (strict_of_interior hx hm.1)

end Parent

namespace Form

variable (f : Form s A p U h) {θ θ' : ℝ} (j l : f.Key)
  (hθ : 1 < θ) (hθ' : 1 < θ')

theorem shifted_kept {x ξ : Space d} (hx : x ∈ (f.boxAt l θ' hθ').carrier)
    (hξ : ∀ i ∈ (chart A).keep, ξ i = 0) {i : Fin d} (hi : i ∈ (chart A).keep) :
    (f.boxAt j θ hθ).lo i ≤ (f.center j - f.center l + ξ + x) i ∧
      (f.center j - f.center l + ξ + x) i ≤ (f.boxAt j θ hθ).hi i := by
  have hb := hx i
  rw [f.lo_kept l hθ' hi,f.hi_kept l hθ' hi] at hb
  rw [f.lo_kept j hθ hi,f.hi_kept j hθ hi]
  have hw := (f.mesh.cell j).width_half i
  have hw' := (f.mesh.cell l).width_half i
  rw [f.mesh.cell_width] at hw hw'
  simp only [PiLp.add_apply,PiLp.sub_apply,hξ i hi,f.center_kept j hi,f.center_kept l hi]
  constructor <;> linarith

include hθ in
theorem movement {ξ : Space d} (hξ : ∀ i ∈ (chart A).keep, ξ i = 0)
    (hsmall : ∀ i, θ' * radius M h i + |ξ i| < θ * radius M h i)
    (hθ₂ : θ < 2) {x : Space d} (hx : x ∈ (f.boxAt l θ' hθ').carrier) :
    let y := f.center j - f.center l + ξ + x
    Safe s A y ∧
      ∀ i, i ∉ (chart A).keep → |y i - f.center j i| ≤ θ * radius M h i := by
  intro y
  have hd (i : Fin d) (hi : i ∉ (chart A).keep) :
      |y i - f.center j i| ≤ θ * radius M h i := by
    have hu := ((f.bound_dep l hθ' hi).mp (hx i)).2
    have he : y i - f.center j i = (x i - f.center l i) + ξ i := by
      unfold y; simp only [PiLp.add_apply,PiLp.sub_apply]; ring
    rw [he]
    exact (abs_add_le _ _).trans ((add_le_add_left hu _).trans (hsmall i).le)
  refine ⟨f.nearby f.large (f.mid_mem j) (fun i => ?_),hd⟩
  by_cases hi : i ∈ (chart A).keep
  · have he := f.shifted_kept j l hθ hθ' hx hξ hi
    rw [f.lo_kept j hθ hi,f.hi_kept j hθ hi] at he
    change |y i - f.center j i| ≤ _
    rw [f.center_kept j hi,abs_le]
    have hm := (f.mesh.cell j).width_half i
    change (f.mesh.cell j).lo i ≤ y i ∧ y i ≤ (f.mesh.cell j).hi i at he
    constructor <;> linarith [(f.width_kept j hi).2]
  exact (hd i hi).trans (mul_le_mul_of_nonneg_right hθ₂.le (f.rpos i).le)

theorem shifted_strict {ξ : Space d} (hin : ∀ c ∈ A, ⟪c.1,ξ⟫ < 0)
    {x : Space d} (hs : Safe s A (f.center j - f.center l + ξ + x))
    {c : Plane d} (hc : c ∈ T.planes) (hx : ⟪c.1,x⟫ ≤ c.2) :
    ⟪c.1,f.center j - f.center l + ξ + x⟫ < c.2 := by
  by_cases ha : c ∈ A
  · have h₁ := (mem_active.mp ((f.openFace j).mem.2 ha)).2
    have h₂ := (mem_active.mp ((f.openFace l).mem.2 ha)).2
    rw [inner_add_right,inner_add_right,inner_sub_right,h₁,h₂]
    linarith [hin c ha]
  exact hs.1 c hc ha

theorem nests (hθ₂ : θ < 2) (hlt : θ' < θ) :
    (f.boxAt j θ hθ).Nests P (f.boxAt l θ' hθ') := by
  obtain ⟨v,hv,hd⟩ := Parent.inward (f.openFace j)
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, θ' * radius M h i + |(t • v) i| < θ * radius M h i := by
    rw [eventually_all]
    intro i
    have hc : Continuous fun t : ℝ => θ' * radius M h i + |(t • v) i| := by fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const
      (by simpa using mul_lt_mul_of_pos_right hlt (f.rpos i))
  obtain ⟨t,ht,ht'⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (a := 0) (s := Ioi (0 : ℝ)))).exists
  have hξ (i) (hi : i ∈ (chart A).keep) : (t • v) i = 0 := by simp [hv i hi]
  have hin (c) (hc : c ∈ A) : ⟪c.1,t • v⟫ < 0 := by
    rw [real_inner_smul_right]
    exact mul_neg_of_pos_of_neg ht' (hd _ hc)
  let ξ := f.center j - f.center l + t • v
  refine ⟨ξ,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ i
    by_cases hi : i ∈ (chart A).keep
    · exact f.shifted_kept j l hθ hθ' hx hξ hi
    have hm := f.movement j l hθ hθ' hξ ht hθ₂ hx
    refine (f.bound_dep j hθ hi).mpr ⟨?_,hm.2 i hi⟩
    have hu := f.sub l hθ' _ hx i
    have h₁ : ⟪-dir i,x⟫ ≤ -T.lo i := by rw [inner_neg_left,dir_inner]; exact neg_le_neg hu.1
    have h₂ : ⟪dir i,x⟫ ≤ T.hi i := by rw [dir_inner]; exact hu.2
    have h₃ := f.shifted_strict j l hin hm.1 (T.low_mem i) h₁
    have h₄ := f.shifted_strict j l hin hm.1 (T.high_mem i) h₂
    simp only [inner_neg_left,dir_inner,neg_lt_neg_iff] at h₃ h₄
    exact ⟨h₃.le,h₄.le⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hm := f.movement j l hθ hθ' hξ ht hθ₂ hx.2
    exact B.interior_of_strict fun n hn =>
      f.shifted_strict j l hin hm.1 (T.normal_mem hn) ((B.mem x).mp hx.1 _ hn)

end Form

end RieszBases.Construction.Subdivision
