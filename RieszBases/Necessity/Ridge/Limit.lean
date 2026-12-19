module

public import RieszBases.Necessity.Ridge.Poly
public import RieszBases.Necessity.Ridge.Approach

@[expose] public section

/-!
# Exact limits of the translated spectral cuts

Every inequality has a pointwise limiting endpoint convention. Those
orthogonal to both motion directions always use a strict inequality.
This gives strong operator convergence without any exceptional sets.
-/

open Filter Topology Set MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Ridge

open Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

def shift (a r : ℝ) : E^(n+2) := consE a (consE r 0)

def horizontal (x : E^(n+2)) : ℝ := x (Fin.succ 0)

theorem inner_shift (v : E^(n+2)) (a r : ℝ) :
    ⟪v,shift a r⟫ = v 0 * a + horizontal v * r := by
  conv_lhs => rw [← consE_tailE v,← consE_tailE (tailE v),shift,inner_consE,
    inner_consE,inner_zero_right,add_zero]
  rfl

def accept (σ τ : Bool) (v : E^(n+2)) : Prop :=
  sign σ * horizontal v < 0 ∨ sign σ * horizontal v = 0 ∧ sign τ * v 0 < 0

def test (σ τ : Bool) (v : E^(n+2)) (b : ℝ) : Set (E^(n+2)) :=
  {x | ⟪v,x⟫ < b ∨ ⟪v,x⟫ = b ∧ accept σ τ v}

theorem mem_test (σ τ : Bool) (v x : E^(n+2)) (b : ℝ) :
    x ∈ test σ τ v b ↔ ⟪v,x⟫ ≤ b ∧ (⟪v,x⟫ = b → accept σ τ v) := by
  simp only [test,mem_ofPred]
  rcases lt_trichotomy ⟪v,x⟫ b with h | h | h
  · simp [h,h.le,h.ne]
  · simp [h]
  · simp [h.not_ge,h.not_gt,h.ne']

theorem measurable_test (σ τ : Bool) (v : E^(n+2)) (b : ℝ) :
    MeasurableSet (test σ τ v b) := by
  by_cases h : accept σ τ v
  · have he : test σ τ v b = {x | ⟪v,x⟫ ≤ b} := by
      ext x; simp [mem_test,h]
    rw [he]; exact measurableSet_le (measurable_const.inner measurable_id) measurable_const
  have he : test σ τ v b = {x | ⟪v,x⟫ < b} := by ext x; simp [test,h]
  rw [he]; exact measurableSet_lt (measurable_const.inner measurable_id) measurable_const

namespace Poly

variable (P : Poly n)

def limit (σ τ : Bool) : Set (E^(n+2)) :=
  {x | ∀ v ∈ P.normals, x ∈ test σ τ v (P.b v)}

theorem limit_mem (σ τ : Bool) (x : E^(n+2)) :
    x ∈ P.limit σ τ ↔ x ∈ P.K ∧
      ∀ v ∈ P.normals, ⟪v,x⟫ = P.b v → accept σ τ v := by
  rw [P.mem]
  simp only [limit,mem_ofPred,mem_test,forall_and]

theorem limit_measurable (σ τ : Bool) : MeasurableSet (P.limit σ τ) := by
  have he : P.limit σ τ = ⋂ v ∈ P.normals, test σ τ v (P.b v) := by
    ext x; simp [limit]
  rw [he]
  exact MeasurableSet.biInter P.normals.countable_toSet fun _ _ => measurable_test _ _ _ _

theorem limit_small (σ τ : Bool) : Suspension.Small (P.limit σ τ) := by
  intro x hx
  exact P.isSmall x ((P.limit_mem _ _ _).mp hx).1

def shifted (a r : ℝ) := {x | shift a r + x ∈ interior P.K}

theorem shifted_measurable (a r : ℝ) : MeasurableSet (P.shifted a r) :=
  (measurable_const_add _) isOpen_interior.measurableSet

theorem eventually_limit (σ τ : Bool) (p : Approach) (x : E^(n+2)) :
    ∀ᶠ j in atTop, (x ∈ P.shifted (sign τ * p.s j) (sign σ * p.t j) ↔ x ∈ P.limit σ τ) := by
  have he : ∀ᶠ j in atTop, ∀ v ∈ P.normals,
      (⟪v,shift (sign τ * p.s j) (sign σ * p.t j) + x⟫ < P.b v ↔
        x ∈ test σ τ v (P.b v)) := by
    rw [eventually_all_finset]
    intro v hv
    filter_upwards [p.eventually_test ⟪v,x⟫ (P.b v) (sign σ * horizontal v) (sign τ * v 0)]
      with j hj
    rw [inner_add_right,inner_shift,show v 0 * (sign τ * p.s j) +
      horizontal v * (sign σ * p.t j) + ⟪v,x⟫ =
      ⟪v,x⟫ + (sign σ * horizontal v * p.t j + sign τ * v 0 * p.s j) by ring]
    exact hj
  filter_upwards [he] with j hj
  simp only [shifted,mem_ofPred,P.mem_interior,limit]
  exact forall_congr' fun v => forall_congr' fun hv => hj v hv

theorem shifted_eq {K : Set (E^(n+2))} {a r : ℝ} {t : E^n}
    (h : P.K = {x | consE a (consE r t) + x ∈ K}) (u v : ℝ) :
    P.shifted u v = {x | consE (a+u) (consE (r+v) t) + x ∈ interior K} := by
  let o := consE a (consE r t)
  have he : interior P.K = (fun x => o+x) ⁻¹' interior K := by
    rw [h]
    exact (Homeomorph.addLeft o).preimage_interior K |>.symm
  have hadd : consE (a+u) (consE (r+v) t) = o + shift u v := by
    unfold o shift
    rw [← consE_add,← consE_add,add_zero]
  ext x
  simp only [shifted,he,mem_ofPred,mem_preimage,hadd,add_assoc]

theorem limit_bound {K : Set (E^(n+2))} {D : Data n} {a r : ℝ}
    (h : P.K = {x | consE a (consE r D.t) + x ∈ K})
    (hg : ∀ᵐ r : ℝ, ∀ᵐ a : ℝ, |a| < 1 / 16 → |r| < 1 / 16 → D.Good K a r)
    (ha : |a| < 1 / 32) (hr : |r| < 1 / 32) (σ τ : Bool) :
    ‖D.cut (P.limit σ τ) - D.stationary‖ < 1 := by
  obtain ⟨p,hp⟩ := exists_good_approach hg ha hr σ τ
  refine lt_of_le_of_lt (D.bound_small (P.limit_small σ τ) ?_) D.gap_lt
  let B (j : ℕ) := P.shifted (sign τ * p.s j) (sign σ * p.t j)
  refine D.bound_of_limit (B := B) (fun _ => P.shifted_measurable _ _)
    (P.limit_measurable σ τ) (fun θ => P.eventually_limit σ τ p _) ?_
  intro j
  have he := P.shifted_eq h (sign τ * p.s j) (sign σ * p.t j)
  exact Eq.mpr (congrArg (fun U => ‖D.proj U - D.M‖ ≤ gap D.γ) he) (hp j)

end Poly

end RieszBases.Ridge
