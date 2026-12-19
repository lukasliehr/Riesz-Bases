module

public import RieszBases.Sufficiency.Criterion.Back

@[expose] public section

/-!
# Exponential columns and the first derivatives in kernel coordinates
-/
open Set MeasureTheory Filter
open scoped ENNReal ComplexConjugate InnerProductSpace

noncomputable section
namespace RieszBases.Criterion

open Multiscale

variable {d N J : ℕ} {P A Z : Set (Space d)}

theorem e_flip (x y : Space d) : e x y = e y x := by rw [e,e,real_inner_comm]

theorem e_neg (x y : Space d) : e x (-y) = conj (e x y) := by
  apply mul_left_cancel₀ (e_ne_zero x y)
  rw [← e_add_right,add_neg_cancel,e_zero_right,e_mul_conj]

theorem phase_add (v x y : Space d) : phase v (x + y) = phase v x + phase v y := by
  simp [phase,inner_add_right,mul_add]

theorem derivative_add (p : Poly d) (x v w : Space d) :
    derivative N p x (v+w) = derivative N p x v + derivative N p x w := by
  simp [derivative,phase,inner_add_left,add_mul,mul_add,Finset.sum_add_distrib]

theorem derivative_smul (p : Poly d) (x v : Space d) (t : ℝ) :
    derivative N p x (t • v) = (t : ℂ) * derivative N p x v := by
  simp only [derivative,phase,real_inner_smul_left,Complex.ofReal_mul,Finset.mul_sum,map_mul,
    Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun _ _ => by ring

namespace Stage
variable (M : Stage N P A Z J)

theorem e_lattice (hN : 0 < N) (x : Space d) (n m : Index d) :
    e (x + freq N n) (scaled N m) = e (scaled N m) x := by
  rw [e_add_left,freq,dual_period hN,mul_one,e_flip]

theorem transform_exp (x : M.patch.locus) (n : Index d) (y : Space d) (r : Row d J) :
    M.transform (e (x.val + freq N n)) y r =
      e (x.val + freq N n) (y + M.offset r) * conj (eval N (M.terms r) x) := by
  simp only [transform,eval,map_sum,map_mul,Complex.conj_conj,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← add_assoc,e_add_right _ (y + _),e_lattice M.pos]
  ring

theorem transform_dexp (x : M.patch.locus) (n : Index d) (y v : Space d) (r : Row d J)
    (hz : eval N (M.terms r) x = 0) :
    M.transform (fun a => phase v a * e (x.val + freq N n) a) y r =
      e (x.val + freq N n) (y + M.offset r) * conj (derivative N (M.terms r) x v) := by
  let ξ := x.val + freq N n
  let z := y + M.offset r
  have he : M.transform (e ξ) y r = 0 := by
    rw [M.transform_exp,hz,map_zero,mul_zero]
  conv_rhs => rw [← zero_add (_ * _)]
  rw [← mul_zero (phase v z), ← he]
  simp only [transform,derivative,map_sum,map_mul,Complex.conj_conj,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold ξ z
  rw [← add_assoc,phase_add,e_add_right _ (y + _),e_lattice M.pos]
  ring

theorem generator_zero (x : M.patch.locus) (s : Bool) :
    eval N (M.patch.generator s) x = 0 := by
  cases s
  · exact (M.patch.zero x.val x.property).2
  · exact (M.patch.zero x.val x.property).1

namespace Samples
variable {M} (F : M.Samples)

def target (j : Fin J) (p : F.picks) :=
  conj (e (F.ξ p) (M.steps.t j) * ∑ l ∈ M.steps.Λ j, e (F.ξ p) (scaled N l))

theorem target_bound (j : Fin J) (p : F.picks) :
    ‖F.target j p‖ ≤ (M.steps.Λ j).card := by
  rw [target,Complex.norm_conj,norm_mul,norm_e,one_mul]
  exact (norm_sum_le _ _).trans (by simp [norm_e])

theorem displacements :
    ∃ v : Fin J → F.picks → Space d,
      (∀ j, ∃ C : ℝ, 0 < C ∧ ∀ p, ‖v j p‖ ≤ C) ∧
      ∀ j p, derivative N M.patch.p (F.s p.val.1) (v j p) = F.target j p ∧
        derivative N M.patch.q (F.s p.val.1) (v j p) = conj (F.target j p) := by
  have h (i : M.slot) (z : ℂ) := M.patch.surj (F.s i) (F.s i).property z
  choose w hw hw' using h
  let v := fun j p => (F.target j p).re • w p.val.1 1 +
    (F.target j p).im • w p.val.1 Complex.I
  refine ⟨v,?_,?_⟩
  · intro j
    let B := fun i : M.slot => ((M.steps.Λ j).card : ℝ) *
      (‖w i 1‖ + ‖w i Complex.I‖)
    obtain ⟨C,hC⟩ := (Set.finite_range B).bddAbove
    refine ⟨max 1 C, lt_of_lt_of_le one_pos (le_max_left _ _),fun p => ?_⟩
    refine le_trans ?_ ((hC (Set.mem_range_self p.val.1)).trans (le_max_right _ _))
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    unfold B
    rw [mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans (F.target_bound j p))
        (norm_nonneg _))
      (mul_le_mul_of_nonneg_right ((Complex.abs_im_le_norm _).trans (F.target_bound j p))
        (norm_nonneg _))
  · intro j p
    have e := Complex.re_add_im (F.target j p)
    simp only [v,derivative_add,derivative_smul,hw,hw',mul_one]
    exact ⟨e,by simpa only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,map_one,mul_one] using congrArg (starRingEnd ℂ) e⟩


theorem base_value (p : F.picks) (y : Space d) (r : M.allRows) :
    M.transform (e (F.ξ p)) y r.val =
      if grade r.val = 0 then F.column p (y,r) else 0 := by
  rcases r with ⟨m|⟨j,s,l⟩,hr⟩
  · rw [transform_base]
    simp only [grade,ite_true]
    simp only [ξ,e_add_right,e_lattice M.pos,column,v,Steps.value,Steps.mono,Complex.conj_conj]
  · rw [ξ,M.transform_exp]
    simp only [terms,M.generator_zero,map_zero,mul_zero,grade,Fin.succ_ne_zero,ite_false]

theorem signed_exp (ξ : Space d) (s : Bool) (x : Space d) :
    e ξ (signed s x) = if s then e ξ x else conj (e ξ x) := by
  cases s <;> simp [signed,e_neg]

theorem directional_target (j : Fin J) (p : F.picks) (w : Space d)
    (hw : derivative N M.patch.p (F.s p.val.1) w = F.target j p ∧
      derivative N M.patch.q (F.s p.val.1) w = conj (F.target j p)) (s : Bool) :
    conj (derivative N (M.patch.generator s) (F.s p.val.1) w) =
      e (F.ξ p) (signed s (M.steps.t j)) *
        ∑ l ∈ M.steps.Λ j, e (F.ξ p) (scaled N (signed s l)) := by
  cases s <;> simp [Patch.generator,signed,hw,target,e_neg,map_sum]

def evaluateAt (p : F.picks) (y : Space d) (v : M.patch.locus → ℂ) :=
  e (F.ξ p) y * conj (v (F.s p.val.1))

theorem derivative_value (p : F.picks) (j : Fin J) (w : Space d)
    (hw : derivative N M.patch.p (F.s p.val.1) w = F.target j p ∧
      derivative N M.patch.q (F.s p.val.1) w = conj (F.target j p))
    (y : Space d) (k : Fin J) (s : Bool) (m : Index d) (z : Space d) (l : Index d)
    (he : z + scaled N l = M.move j s (y + M.offset (.inr (k,s,m)))) :
    M.transform (fun a => phase w a * e (F.ξ p) a) y (.inr (k,s,m)) =
      F.evaluateAt p z (M.steps.column M.patch j (s,l)) := by
  rw [ξ,M.transform_dexp (F.s p.val.1) p.val.2 y w (.inr (k,s,m)) (M.generator_zero _ s)]
  change e (F.ξ p) _ * conj (derivative N (M.patch.generator s) _ _) = _
  rw [F.directional_target _ _ _ hw,← mul_assoc,← e_add_right,← move,← he,e_add_right]
  unfold evaluateAt
  simp only [Steps.column,Steps.mono,Finset.sum_apply,map_sum,Complex.conj_conj,
    scaled_add,e_add_left,Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [ξ,e_lattice M.pos,e_lattice M.pos]
  ring

theorem derivative_same (p : F.picks) (j : Fin J) (w : Space d)
    (hw : derivative N M.patch.p (F.s p.val.1) w = F.target j p ∧
      derivative N M.patch.q (F.s p.val.1) w = conj (F.target j p))
    (y : Space d) (s : Bool) (m : Index d) :
    M.transform (fun a => phase w a * e (F.ξ p) a) y (.inr (j,s,m)) =
      F.evaluateAt p y (M.steps.column M.patch j (s,m)) := by
  apply F.derivative_value p j w hw
  rw [M.point_undo,M.move_undo]

end Samples
end Stage
end RieszBases.Criterion
