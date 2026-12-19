module

public import RieszBases.Necessity.Suspension.Sections
public import RieszBases.Necessity.Suspension.Mode

@[expose] public section

/-!
# Moving the sequence index through the product identification

Each sequence coordinate gives an orthogonal summand in the product space.
The resulting unitary has the expected formula for representatives.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

noncomputable section

namespace RieszBases.Suspension

local notation "T^" n => UnitAddTorus (Fin n)

variable {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν]
  [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)]
  (ι : Type*) [DecidableEq ι] [Countable ι]

abbrev seqL2 := lp (fun _ : ι => Lp ℂ 2 ν) 2

abbrev productMeasure := (volume : Measure (T^2)).prod ν

abbrev productL2 := Lp ℂ 2 (productMeasure ν)

def incl (i : ι) : productL2 ν →ₗᵢ[ℂ] Space (seqL2 ν ι) :=
  let T := lp.singleContinuousLinearMap ℂ (fun _ : ι => Lp ℂ 2 ν) 2 i
  let U := T.compLpL 2 (volume : Measure (T^2))
  ((U.toLinearMap.isometryOfInner fun x y => by
    change ⟪T.compLp x, T.compLp y⟫_ℂ = ⟪x,y⟫_ℂ
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [T.coeFn_compLp x, T.coeFn_compLp y] with s h₁ h₂
    rw [h₁,h₂]
    change ⟪(lp.single 2 i (x s) : seqL2 ν ι), lp.single 2 i (y s)⟫_ℂ = _
    rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_same])).comp
      (curryL2 volume ν).toLinearIsometry

omit [Countable ι] in
private theorem coeFn_incl (i : ι) (f : productL2 ν) :
    (incl ν ι i f : (T^2) → seqL2 ν ι) =ᵐ[volume]
      fun s => lp.single 2 i (curryL2 volume ν f s) :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ι => Lp ℂ 2 ν) 2 i).coeFn_compLp
    (curryL2 volume ν f)

omit [Countable ι] in
private theorem orthogonal_incl :
    OrthogonalFamily ℂ (fun _ : ι => productL2 ν) (incl ν ι) := by
  intro i j hij f g
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_incl ν ι i f, coeFn_incl ν ι j g] with s h₁ h₂
  rw [h₁,h₂,lp.inner_single_left,lp.single_apply,Pi.single_eq_of_ne hij,inner_zero_right]
  rfl

def coord (i : ι) (x : Space (seqL2 ν ι)) : Space (Lp ℂ 2 ν) :=
  (lp.evalCLM ℂ (fun _ : ι => Lp ℂ 2 ν) 2 i).compLp x

omit [IsFiniteMeasure ν] [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)] [DecidableEq ι]
  [Countable ι] in
private theorem coeFn_coord (i : ι) (x : Space (seqL2 ν ι)) :
    (coord ν ι i x : (T^2) → Lp ℂ 2 ν) =ᵐ[volume] fun s => x s i :=
  (lp.evalCLM ℂ (fun _ : ι => Lp ℂ 2 ν) 2 i).coeFn_compLp x

omit [Countable ι] in
private theorem inner_incl (i : ι) (x : Space (seqL2 ν ι)) (f : productL2 ν) :
    ⟪x,incl ν ι i f⟫_ℂ = ⟪coord ν ι i x,curryL2 volume ν f⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_coord ν ι i x, coeFn_incl ν ι i f] with s h₁ h₂
  rw [h₁,h₂,lp.inner_single_right]

theorem hilbertSum_incl : IsHilbertSum ℂ (fun _ : ι => productL2 ν) (incl ν ι) := by
  refine IsHilbertSum.mk (orthogonal_incl ν ι) ?_
  rw [← eq_top_iff, ← Submodule.orthogonal_eq_bot_iff, Submodule.orthogonal_closure]
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  have h : ∀ i, coord ν ι i x = 0 := by
    intro i
    let f := (curryL2 volume ν).symm (coord ν ι i x)
    have h₁ : ⟪x,incl ν ι i f⟫_ℂ = 0 := (Submodule.mem_orthogonal' _ _).1 hx _
      ((le_iSup (fun b => LinearMap.range (incl ν ι b).toLinearMap) i)
        (show incl ν ι i f ∈ LinearMap.range (incl ν ι i).toLinearMap from ⟨f,rfl⟩))
    rw [inner_incl, show curryL2 volume ν f = _ from (curryL2 volume ν).apply_symm_apply _,
      inner_self_eq_zero] at h₁
    exact h₁
  refine Lp.ext ?_
  have ha : ∀ᵐ s ∂volume, ∀ i, x s i = 0 := by
    rw [ae_all_iff]
    intro i
    have hc := coeFn_coord ν ι i x
    rw [h] at hc
    exact hc.symm.trans (Lp.coeFn_zero _ _ _)
  filter_upwards [ha,Lp.coeFn_zero (seqL2 ν ι) 2 volume] with s hs h₀
  rw [h₀, Pi.zero_apply]
  exact lp.ext (funext hs)

def roll : Space (seqL2 ν ι) ≃ₗᵢ[ℂ] seqL2 (productMeasure ν) ι :=
  (hilbertSum_incl ν ι).linearIsometryEquiv

theorem coord_roll (i : ι) (x : Space (seqL2 ν ι)) :
    curryL2 volume ν (roll ν ι x i) = coord ν ι i x := by
  refine ext_inner_right ℂ fun g => ?_
  obtain ⟨f,rfl⟩ := (curryL2 volume ν).surjective g
  have he : (roll ν ι).symm (lp.single 2 i f) = incl ν ι i f :=
    (hilbertSum_incl ν ι).linearIsometryEquiv_symm_apply_single _
  rw [(curryL2 volume ν).inner_map_map, ← lp.inner_single_right, ← inner_incl, ← he,
    ← (roll ν ι).inner_map_map x, LinearIsometryEquiv.apply_symm_apply]

theorem coeFn_roll (i : ι) (x : Space (seqL2 ν ι)) :
    ∀ᵐ s ∂volume, ∀ᵐ a ∂ν, roll ν ι x i (s,a) = x s i a := by
  have he := coeFn_curryL2 (μ := volume) (ν := ν) (roll ν ι x i)
  rw [coord_roll] at he
  filter_upwards [he,coeFn_coord ν ι i x] with s hs h
  rw [← h]
  exact hs.symm

end RieszBases.Suspension
