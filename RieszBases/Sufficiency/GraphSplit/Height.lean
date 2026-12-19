module

public import RieszBases.Sufficiency.GraphSplit.Defs

@[expose] public section

/-!
# Graph coordinates for an arbitrary signed vertical normal
-/
open Set MeasureTheory Filter
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section
namespace RieszBases.Construction.Subdivision.Tile.Graph

open Criterion Relations

variable {d : ℕ} {P : Set (Space d)} {B : Normal P} {T : Tile d}
    (h : T.Graph B)

def height (x : Space d) := x h.k + (1 - ⟪h.normal,x⟫) / h.normal h.k

def point (x : Space d) := x + (h.height x - x h.k) • dir h.k

theorem point_inner (x : Space d) : ⟪h.normal,h.point x⟫ = 1 := by
  rw [point,inner_add_right,real_inner_smul_right,inner_dir,height,add_sub_cancel_left,
    div_mul_cancel₀ _ h.nz,add_sub_cancel]

theorem point_coord (x : Space d) : h.point x h.k = h.height x := by simp [point,dir]

theorem point_other (x : Space d) {i : Fin d} (hi : i ≠ h.k) :
    h.point x i = x i := by simp [point,dir,hi]

theorem height_mem {x : Space d} (hx : x ∈ T.carrier) :
    h.height x ∈ Ioo (T.lo h.k) (T.hi h.k) := by
  obtain ⟨t,ht,he⟩ := h.crosses x hx
  rw [inner_add_right,real_inner_smul_right,inner_dir] at he
  have hh : h.height x = t := by
    rw [height,show 1 - ⟪h.normal,x⟫ = (t - x h.k) * h.normal h.k by linarith,
      mul_div_cancel_right₀ _ h.nz]
    ring
  rwa [hh]

theorem point_mem {x : Space d} (hx : x ∈ T.carrier) : h.point x ∈ T.carrier := by
  intro i
  by_cases hi : i = h.k
  · subst i
    rw [h.point_coord]
    exact ⟨(h.height_mem hx).1.le,(h.height_mem hx).2.le⟩
  rw [h.point_other _ hi]
  exact hx _

theorem mem_P {x : Space d} (hx : x ∈ T.carrier) :
    x ∈ P ↔ ⟪h.normal,x⟫ ≤ 1 := by
  refine ⟨fun hp => (B.mem x).mp hp _ h.mem,fun he => (B.mem _).mpr ?_⟩
  intro n hn
  by_cases he' : n = h.normal
  · rwa [he']
  exact (h.strict x hx n hn he').le

theorem interior_P {x : Space d} (hx : x ∈ T.carrier)
    (h₀ : ⟪h.normal,x⟫ < 1) : x ∈ interior P := by
  refine B.interior_of_strict ?_
  intro n hn
  by_cases he : n = h.normal
  · rwa [he]
  exact h.strict x hx n hn he

theorem inner_eq (x : Space d) :
    ⟪h.normal,x⟫ = 1 + (x h.k - h.height x) * h.normal h.k := by
  have he := h.point_inner x
  rw [point,inner_add_right,real_inner_smul_right,inner_dir] at he
  linarith

theorem height_sub (x y : Space d) :
    h.height x - h.height y = (x-y) h.k - ⟪h.normal,x-y⟫ / h.normal h.k := by
  rw [height,height,PiLp.sub_apply,inner_sub_right]; ring

theorem height_eq_of_same {x y : Space d} (he : ∀ i, i ≠ h.k → x i = y i) :
    h.height x = h.height y := by
  have eq : x - y = (x h.k - y h.k) • dir h.k := by
    ext i
    by_cases hi : i = h.k
    · simp [hi,dir]
    · simp [dir,hi,he i hi]
  rw [← sub_eq_zero,h.height_sub,PiLp.sub_apply,eq,real_inner_smul_right,inner_dir,
    mul_div_cancel_right₀ _ h.nz,sub_self]

theorem height_continuous : Continuous h.height := by
  unfold height
  fun_prop

theorem margin :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ T.carrier,
      T.lo h.k + r ≤ h.height x ∧ h.height x + r ≤ T.hi h.k := by
  let f := fun x => min (h.height x - T.lo h.k) (T.hi h.k - h.height x)
  obtain ⟨x,hx,he⟩ := T.compact.exists_isMinOn ⟨_,T.mid_mem⟩
    (show Continuous f by unfold f; have := h.height_continuous; fun_prop).continuousOn
  have hh := h.height_mem hx
  refine ⟨f x,lt_min (sub_pos.mpr hh.1) (sub_pos.mpr hh.2),fun y hy => ?_⟩
  have hu : f x ≤ f y := he hy
  exact ⟨by linarith [(le_min_iff.mp hu).1],by linarith [(le_min_iff.mp hu).2]⟩

def slope := 1 + ‖h.normal‖ * (d+1 : ℝ) / |h.normal h.k|

theorem slope_ge : 1 ≤ h.slope := le_add_of_nonneg_right (by positivity)

theorem slope_bound {r : ℝ} (hr : 0 ≤ r) {x y : Space d}
    (he : ∀ i, i ≠ h.k → |x i - y i| ≤ r) :
    |h.height x - h.height y| ≤ h.slope * r := by
  let z := WithLp.toLp 2 (fun i => if i = h.k then y i else x i)
  have hz : z h.k = y h.k := by simp [z]
  have hx : h.height x = h.height z :=
    h.height_eq_of_same fun i hi => by simp [z,hi]
  have hn : Near r z y := by
    intro i
    by_cases hi : i = h.k
    · simp [hi,hz,hr]
    · simpa [z,hi] using he i hi
  rw [hx,h.height_sub,PiLp.sub_apply,hz,sub_self,zero_sub,abs_neg,abs_div]
  have hb := hn.bound hr
  rw [dist_eq_norm] at hb
  calc
    _ ≤ ‖h.normal‖ * ((d+1 : ℝ) * r) / |h.normal h.k| := by
      exact div_le_div_of_nonneg_right ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hb (norm_nonneg _))) (abs_nonneg _)
    _ ≤ _ := by unfold slope; rw [add_mul (1:ℝ),one_mul,div_mul_eq_mul_div,mul_assoc]
                exact le_add_of_nonneg_left hr

end RieszBases.Construction.Subdivision.Tile.Graph
