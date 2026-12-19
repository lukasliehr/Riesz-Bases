module

public import RieszBases.Sufficiency.Relations.Guards

@[expose] public section

/-!
# Support function bounds for the chosen lattice points

For a fixed direction, rounding toward increasing inner product compares
the support function of the selected points with (1-η/4) times that of P.
This simultaneously controls the larger exterior test region and the
small cube where the multipliers are supported.
-/

open Set Module
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction

open Criterion Relations

variable {N d : ℕ} {a r η : ℝ} {P Z : Set (Space d)}

/-- Coordinate thickening by a closed cube. -/
def thicken (P : Set (Space d)) (r : ℝ) : Set (Space d) :=
  {z | ∃ x ∈ P, z - x ∈ cube0 d r}

theorem mem_thicken_self {x : Space d} (hx : x ∈ P) (hr : 0 ≤ r) : x ∈ thicken P r :=
  ⟨x,hx,by rw [sub_self]; exact cube0_zero hr⟩

theorem inner_dir (x : Space d) (i : Fin d) : ⟪x,dir i⟫ = x i := by
  rw [real_inner_comm]
  simp [dir, EuclideanSpace.inner_single_left]

theorem scaled_axis (N : ℕ) (i : Fin d) :
    scaled N (axis i) = (N : ℝ)⁻¹ • dir i := by
  ext j
  by_cases h : j = i
  · subst j; simp [scaled_apply,dir]
  · simp [scaled_apply,dir,h]

theorem Sites.axis (S : Sites N P Z η a) (B : Body P r) (s : Scale N r η a) (i : Fin d) :
    Relations.axis i ∈ S.points := ⟨axis_ne_zero i, Or.inl (B.axis_mem s i)⟩

theorem Sites.support (S : Sites N P Z η a) (B : Body P r) (s : Scale N r η a)
    (hd : 3 ≤ d) :
    ∃ h : Space d → ℝ, (∀ u, ∀ m ∈ S.points, ⟪scaled N m,u⟫ ≤ h u) ∧
      (∀ u, ∃ m ∈ S.points, ⟪scaled N m,u⟫ = h u) := by
  classical
  let T := (S.finite B s).toFinset
  have hn : T.Nonempty := ⟨_,((S.finite B s).mem_toFinset).mpr (S.axis B s ⟨0,by omega⟩)⟩
  have hh (u : Space d) : ∃ t : ℝ, (∀ m ∈ S.points, ⟪scaled N m,u⟫ ≤ t) ∧
      ∃ m ∈ S.points, ⟪scaled N m,u⟫ = t := by
    obtain ⟨i,hi,ht⟩ := Finset.exists_max_image T (fun m => ⟪scaled N m,u⟫) hn
    exact ⟨_,fun m hm => ht m (((S.finite B s).mem_toFinset).mpr hm),
      i, ((S.finite B s).mem_toFinset).mp hi,rfl⟩
  choose h h₁ h₂ using hh
  exact ⟨h,h₁,h₂⟩

/-- All estimates needed about h, including a coordinate enclosure of ηR. -/
structure Bounds (N : ℕ) (P : Set (Space d)) (a η : ℝ) (D : Set (Index d))
    (h : Space d → ℝ) : Prop where
  pos : ∀ u, u ≠ 0 → 0 < h u
  upper : ∀ u, ∀ m ∈ D, ⟪scaled N m,u⟫ ≤ h u
  attains : ∀ u, ∃ m ∈ D, ⟪scaled N m,u⟫ = h u
  small : cube0 d a ⊆ hullBounds h η
  large : thicken P (5*a) ⊆ hullBounds h (1+η)
  bound : hullBounds h η ⊆ cube0 d η

theorem Sites.bounds (S : Sites N P Z η a) (B : Body P r) (s : Scale N r η a)
    (hd : 3 ≤ d) : ∃ h, Bounds N P a η S.points h := by
  obtain ⟨h,hub,hmax⟩ := S.support B s hd
  have hn : 0 < (N : ℝ) := by exact_mod_cast s.npos
  have hsym (u : Space d) (m : Index d) (hm : m ∈ S.points) : |⟪scaled N m,u⟫| ≤ h u := by
    have hh := hub u _ (S.neg B hm)
    rw [Relations.scaled_neg,inner_neg_left] at hh
    exact abs_le.mpr ⟨by linarith,hub u _ hm⟩
  have h0 (u : Space d) : 0 ≤ h u :=
    (abs_nonneg _).trans (hsym u _ (S.axis B s ⟨0,by omega⟩))
  have hpos (u : Space d) (hu : u ≠ 0) : 0 < h u := by
    by_contra! hle
    apply hu
    ext i
    have hi := le_trans (hsym u _ (S.axis B s i)) hle
    rw [abs_nonpos_iff, scaled_axis, real_inner_smul_left, real_inner_comm, inner_dir] at hi
    exact (mul_eq_zero.mp hi).resolve_left (inv_ne_zero hn.ne')
  have hp (u : Space d) (x : Space d) (hx : x ∈ P) : (1-η/4)*⟪x,u⟫ ≤ h u := by
    obtain ⟨m,hm,hl⟩ := B.core_approx s hx u
    by_cases hz : m = 0
    · rw [hz,scaled_zero,inner_zero_left] at hl
      exact hl.trans (h0 u)
    exact hl.trans (hub _ m ⟨hz,Or.inl hm⟩)
  have he := s.eta
  have he' := s.small
  have hα : 0 < 1-η/4 := by linarith
  have hβ : 0 < η/2 := by linarith
  have hslab (u : Space d) (x : Space d) (hx : x ∈ cube0 d (5*a)) :
      (1-η/4)*⟪x,u⟫ ≤ η/2 * h u := by
    have hmem : (η/2)⁻¹ • x ∈ P := by
      apply B.inner
      intro i
      rw [PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hβ),inv_mul_le_iff₀ hβ]
      linarith [hx i,s.size,s.apos]
    have hh := hp u _ hmem
    rw [real_inner_smul_left, mul_left_comm, inv_mul_le_iff₀ hβ] at hh
    exact hh
  refine ⟨h,hpos,hub,hmax,?_,?_,?_⟩
  · intro x hx u
    have hs := hslab u x (cube0_mono (by linarith [s.apos] : a ≤ 5*a) hx)
    apply le_of_mul_le_mul_left _ hα
    exact hs.trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (h0 _))
  · rintro z ⟨x,hx,hz⟩ u
    have hs := hslab u (z-x) hz
    rw [inner_sub_left,mul_sub] at hs
    apply le_of_mul_le_mul_left _ hα
    calc
      _ ≤ (1+η/2)*h u := by linarith [hp u x hx]
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (h0 _)
  · intro x hx i
    have hcoord (u : Space d) (hu : ∀ z ∈ P, ⟪z,u⟫ ≤ 1) : ⟪x,u⟫ ≤ η := by
      obtain ⟨m,hm,heq⟩ := hmax u
      have hh := hx u
      rw [← heq] at hh
      exact hh.trans (mul_le_of_le_one_right he.le (hu _ (S.inside B s hm)))
    have hu := hcoord (dir i) fun z hz => by rw [inner_dir]; exact (abs_le.mp (B.outer hz i)).2
    have hl := hcoord (-dir i) fun z hz => by
      rw [inner_neg_right, inner_dir]; linarith [(abs_le.mp (B.outer hz i)).1]
    rw [inner_dir] at hu
    rw [inner_neg_right, inner_dir] at hl
    exact abs_le.mpr ⟨by linarith,hu⟩

end RieszBases.Construction
