module

public import RieszBases.Necessity.Suspension.Factor
public import RieszBases.Necessity.Suspension.Vacuum

@[expose] public section

/-!
# Line and point factors, supports and products

At frequency zero the chosen eigenfunction is constantly one. On the other
eigenspaces the maximal patch may have smaller support. Multiplication gives
the inclusion between the three supports needed by the ridge comparison.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal

noncomputable section

namespace RieszBases.Suspension.Data

local notation "E^" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} (D : Data n)

theorem joint_Ω : D.joint D.Ω = D.Ω := (D.joint_iff _).2 D.twist_zero_Ω

theorem fixed_Ω (v : E^2) : D.fixed v D.Ω = D.Ω :=
  (D.fixed_iff _ _).2 fun _ => D.twist_zero_Ω _

def linePatch (v : E^2) (a : ℝ) :
    D.Patch (fun t : ℝ => t • v) (fun t => Cutoff.phase (t*a)) :=
  (D.exists_patch _ _ fun _ => Cutoff.phase_norm _).some

def constantPatch : D.Patch id (fun v => e v (0 : E^2)) where
  g := 1
  meas := measurable_one
  unit _ := Or.inr norm_one
  eigen i := ae_of_all _ fun _ => by simp
  maximal _ _ := ae_of_all _ fun _ h => (one_ne_zero h).elim

open Classical in
def pointPatch (z : E^2) : D.Patch id (fun v => e v z) :=
  if h : z = 0 then h.symm ▸ D.constantPatch else
    (D.exists_patch _ _ fun _ => norm_e _ _).some

theorem pointPatch_zero : D.pointPatch 0 = D.constantPatch := by
  rw [pointPatch,dite_eq_left rfl]

theorem pointPatch_zero_set : (D.pointPatch 0).set = univ := by
  rw [D.pointPatch_zero]
  ext y
  exact iff_of_true one_ne_zero (mem_univ _)

theorem line_factor (v : E^2) (a : ℝ) :
    D.line v a = (D.linePatch v a).op * D.fixed v * star (D.linePatch v a).op := by
  have he : band n (fun t : ℝ => t • v) 1 = lineSet n v 0 := by
    simpa only [mul_zero,Cutoff.phase_zero,Pi.one_def] using band_line n v 0
  have h := (D.linePatch v a).factor (fun _ => Cutoff.phase_norm _)
  rw [band_line,he] at h
  exact h

theorem point_factor (z : E^2) :
    D.point z = (D.pointPatch z).op * D.joint * star (D.pointPatch z).op := by
  have he : band n id 1 = pointSet n 0 := by
    simpa only [e_zero_right,Pi.one_def] using band_point n 0
  have h := (D.pointPatch z).factor (fun _ => norm_e _ _)
  rw [band_point,he] at h
  exact h

namespace Patch

variable {ι : Type*} {D} {v : ι → E^2} {c : ι → ℂ} (P : D.Patch v c)

def vec : Lp ℂ 2 D.μ := mulL2 D.μ P.g P.meas 1 P.bound (Lp.const 2 D.μ 1)

theorem coeFn_vec : (P.vec : D.Y → ℂ) =ᵐ[D.μ] P.g := by
  filter_upwards [coeFn_mulL2 D.μ P.g P.meas 1 P.bound (Lp.const 2 D.μ 1),
    Lp.coeFn_const 2 D.μ (1:ℂ)] with y h₁ h₂
  rw [vec,h₁,h₂,Function.const_apply,mul_one]

theorem op_Ω : P.op D.Ω = lp.single 2 0 P.vec := by
  rw [op,left,Ω,lpTwist_single]
  rfl

theorem norm_vec_sq : ‖P.vec‖ ^ 2 = D.μ.real P.set := by
  rw [L2_norm_sq_eq_integral]
  have he : (fun y => ‖P.vec y‖ ^ 2) =ᵐ[D.μ] P.set.indicator (fun _ => (1:ℝ)) := by
    filter_upwards [P.coeFn_vec] with y hy
    rw [hy]
    rcases P.unit y with h | h
    · have hnot : y ∉ P.set := fun hn => hn h
      rw [h, norm_zero, indicator_of_notMem hnot]
      norm_num
    · have hm : y ∈ P.set := norm_ne_zero_iff.mp (by rw [h]; norm_num)
      rw [h, indicator_of_mem hm,one_pow]
  rw [integral_congr_ae he,integral_indicator P.measurableSet,setIntegral_const,smul_eq_mul,mul_one]

end Patch

theorem overlap_ae (z w : E^2) :
    ∀ᵐ y ∂D.μ, y ∈ (D.pointPatch z).set ∩ (D.pointPatch w).set →
      y ∈ (D.pointPatch (z+w)).set := by
  let P := D.pointPatch z
  let Q := D.pointPatch w
  let R := D.pointPatch (z+w)
  let f := mulL2 D.μ P.g P.meas 1 P.bound Q.vec
  have hf : (f : D.Y → ℂ) =ᵐ[D.μ] fun y => P.g y * Q.g y := by
    filter_upwards [coeFn_mulL2 D.μ P.g P.meas 1 P.bound Q.vec,Q.coeFn_vec] with y h₁ h₂
    exact h₁.trans (congrArg (P.g y * ·) h₂)
  have he : D.Eigen id (fun v => e v (z+w)) f := by
    intro i
    filter_upwards [(D.measurePreserving_act i 0).quasiMeasurePreserving.ae_eq_comp hf,
      hf, P.eigen i, Q.eigen i] with y h₁ h₂ h₃ h₄
    simp only [Function.comp_apply,id_eq] at h₁ h₃ h₄ ⊢
    rw [h₁,h₃,h₄,h₂,e_add_right]
    ring
  filter_upwards [R.maximal f he,hf] with y hs hh hy
  exact fun h => (mul_ne_zero hy.1 hy.2) (hh.symm.trans (hs h))

theorem overlap_measure (z w : E^2) :
    D.μ.real ((D.pointPatch (z+w)).set ∪ ((D.pointPatch z).set ∩ (D.pointPatch w).set)) =
      D.μ.real (D.pointPatch (z+w)).set := by
  rw [measureReal_def,measureReal_def]
  refine congrArg ENNReal.toReal (measure_congr ?_)
  filter_upwards [D.overlap_ae z w] with y hy
  exact propext ⟨fun h => h.elim id hy,Or.inl⟩

end RieszBases.Suspension.Data
