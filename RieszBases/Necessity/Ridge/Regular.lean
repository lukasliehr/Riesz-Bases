module

public import RieszBases.Necessity.Ridge.Limit

@[expose] public section

/-!
# Active inequalities on regular tail slices

Discarding finitely many hyperplanes in each tail leaves only inequalities
in the real plane active. At such a point the first displacement is
possible precisely when all active transverse slopes are nonpositive.
-/

open Filter Topology Set MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Ridge

open Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

theorem split (x : E^(n+2)) :
    consE (x 0) (consE (horizontal x) (tails x)) = x :=
  (congrArg (consE (x 0)) (consE_tailE (tailE x))).trans (consE_tailE x)

theorem inner_split (v x : E^(n+2)) :
    ⟪v,x⟫ = v 0 * x 0 + (horizontal v * horizontal x + ⟪tails v,tails x⟫) := by
  conv_lhs => rw [← split v,← split x,inner_consE,inner_consE]

theorem inner_no_tail {v : E^(n+2)} (hv : tails v = 0) (x : E^(n+2)) :
    ⟪v,x⟫ = v 0 * x 0 + horizontal v * horizontal x := by
  rw [inner_split,hv,inner_zero_left,add_zero]

theorem ae_inner_ne {w : E^n} (hw : w ≠ 0) (c : ℝ) :
    ∀ᵐ y : E^n, ⟪w,y⟫ ≠ c := by
  let W := (ℝ ∙ w)ᗮ
  have ht : W ≠ ⊤ := by
    intro h
    have hm : w ∈ W := h ▸ Submodule.mem_top
    rw [show W = (ℝ ∙ w)ᗮ from rfl,Submodule.mem_orthogonal_singleton_iff_inner_right,
      real_inner_self_eq_norm_sq] at hm
    exact (sq_pos_of_pos (norm_pos_iff.mpr hw)).ne' hm
  let z := (c / ‖w‖ ^ 2) • w
  have hnull : volume ((fun y => -z+y) ⁻¹' (W : Set (E^n))) = 0 := by
    rw [measure_preimage_add]
    exact Measure.addHaar_submodule volume W ht
  rw [ae_iff]
  refine measure_mono_null (fun y hy => ?_) hnull
  have he : ⟪w,y⟫ = c := not_not.mp hy
  change -z+y ∈ (ℝ ∙ w)ᗮ
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_add_right,inner_neg_right,he]
  unfold z
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)),neg_add_cancel]

namespace Poly

variable (P : Poly n)

def Regular (x : E^(n+2)) : Prop :=
  ∀ v ∈ P.normals, ⟪v,x⟫ = P.b v → tails v = 0

def CanMove (σ : Bool) (x : E^(n+2)) : Prop :=
  ∀ v ∈ P.normals, ⟪v,x⟫ = P.b v → tails v = 0 → sign σ * horizontal v ≤ 0

theorem ae_regular (a r : ℝ) :
    ∀ᵐ y : E^n, P.Regular (consE a (consE r y)) := by
  unfold Regular
  rw [eventually_all_finset]
  intro v hv
  by_cases ht : tails v = 0
  · exact ae_of_all _ fun _ _ => ht
  filter_upwards [ae_inner_ne ht (P.b v - v 0 * a - horizontal v * r)] with y hy h
  rw [inner_split] at h
  change v 0 * a + (horizontal v * r + ⟪tails v, y⟫) = P.b v at h
  exact (hy (by linarith)).elim

theorem move {x d : E^(n+2)} (hx : x ∈ P.K)
    (h : ∀ v ∈ P.normals, ⟪v,x⟫ = P.b v → ⟪v,d⟫ ≤ 0) :
    ∃ t : ℝ, 0 < t ∧ x + t • d ∈ P.K := by
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ v ∈ P.normals, ⟪v,x + t • d⟫ ≤ P.b v := by
    rw [eventually_all_finset]
    intro v hv
    rcases ((P.mem _).mp hx v hv).lt_or_eq with hs | hs
    · have ht : Tendsto (fun t : ℝ => ⟪v,x + t • d⟫) (𝓝[>] 0) (𝓝 ⟪v,x⟫) := by
        have hc : Continuous fun t : ℝ => ⟪v,x + t • d⟫ := by fun_prop
        simpa using! (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
      exact (ht.eventually (gt_mem_nhds hs)).mono fun _ ht => ht.le
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    rw [inner_add_right,real_inner_smul_right,hs]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) (h _ hv hs))
  obtain ⟨t,ht,ht'⟩ := (he.and eventually_mem_nhdsWithin).exists
  exact ⟨t,ht',(P.mem _).mpr ht⟩

theorem transverse_move {σ : Bool} {x : E^(n+2)} (hr : P.Regular x) (hx : x ∈ P.K)
    (hm : P.CanMove σ x) :
    ∃ y ∈ P.K, y 0 = x 0 ∧ 0 < sign σ * (horizontal y - horizontal x) := by
  have hd : ∀ v ∈ P.normals, ⟪v,x⟫ = P.b v → ⟪v,shift 0 (sign σ)⟫ ≤ 0 := by
    intro v hv h
    rw [inner_shift,mul_zero,zero_add,mul_comm]
    exact hm v hv h (hr v hv h)
  obtain ⟨t,ht,hy⟩ := P.move hx hd
  refine ⟨_,hy,?_,?_⟩
  · simp [shift]
  · change 0 < sign σ * (horizontal x + t * sign σ - horizontal x)
    cases σ <;> simp [ht]

theorem canMove_of_mem {σ : Bool} {x y : E^(n+2)}
    (hy : y ∈ P.K) (hh : y 0 = x 0)
    (ht : 0 < sign σ * (horizontal y - horizontal x)) :
    P.CanMove σ x := by
  intro v hv he htail
  have h := (P.mem _).mp hy v hv
  rw [inner_no_tail htail,hh] at h
  rw [inner_no_tail htail] at he
  have hs : horizontal v * (horizontal y - horizontal x) ≤ 0 := by linarith
  cases σ <;> simp at ht ⊢
  · exact le_of_not_gt fun h' => (mul_pos_of_neg_of_neg h' (sub_neg.mpr ht)).not_ge hs
  · exact le_of_not_gt fun h' => (mul_pos h' (sub_pos.mpr ht)).not_ge hs

theorem limit_move {σ τ : Bool} {x : E^(n+2)} (hx : x ∈ P.limit σ τ) : P.CanMove σ x := by
  intro v hv he _
  rcases ((P.limit_mem σ τ x).mp hx).2 v hv he with h | h
  · exact h.le
  · exact h.1.le

theorem limit_height {σ τ : Bool} {x : E^(n+2)} (hx : x ∈ P.limit σ τ) :
    ∃ y ∈ P.K, 0 < sign τ * (y 0 - x 0) := by
  obtain ⟨p,_⟩ := exists_approach (P := fun _ _ => True) (by simp) 0 0 σ τ
  obtain ⟨j,hj⟩ := (P.eventually_limit σ τ p x).exists
  refine ⟨_,interior_subset (hj.mpr hx),?_⟩
  change 0 < sign τ * (sign τ * p.s j + x 0 - x 0)
  cases τ <;> simp [p.spos j]

theorem mem_limit_of_move {σ τ : Bool} {x y : E^(n+2)}
    (hr : P.Regular x) (hx : x ∈ P.K) (hm : P.CanMove σ x)
    (hy : y ∈ P.K) (hh : 0 < sign τ * (y 0 - x 0)) :
    x ∈ P.limit σ τ := by
  refine (P.limit_mem _ _ _).mpr ⟨hx,fun v hv he => ?_⟩
  have ht := hr v hv he
  rcases (hm v hv he ht).lt_or_eq with hs | hs
  · exact Or.inl hs
  have hv₁ := (mul_eq_zero.mp hs).resolve_left (sign_ne σ)
  have hv₀ : v 0 ≠ 0 := by
    intro h
    have ha := inner_no_tail ht v
    rw [real_inner_self_eq_norm_sq,P.unit v hv,h,hv₁] at ha
    norm_num at ha
  have h := (P.mem y).mp hy v hv
  rw [inner_no_tail ht,hv₁,zero_mul,add_zero] at h he
  have hm' : v 0 * (y 0 - x 0) ≤ 0 := by linarith
  refine Or.inr ⟨hs,?_⟩
  cases τ <;> simp at hh ⊢
  · exact lt_of_le_of_ne (le_of_not_gt fun h' =>
      (mul_pos_of_neg_of_neg h' (sub_neg.mpr hh)).not_ge hm') hv₀.symm
  · exact lt_of_le_of_ne (le_of_not_gt fun h' =>
      (mul_pos h' (sub_pos.mpr hh)).not_ge hm') hv₀

end Poly

end RieszBases.Ridge
