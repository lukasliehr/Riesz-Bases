module

public import RieszBases.Sufficiency.Relations.PatchBuilder

@[expose] public section

/-!
# Core lattice points in the normalized polytope

An admissible core point m has m/N + A inside P and all its coordinates
strictly below the special coordinate maxima. We obtain the support
estimate by rounding in a direction that increases the linear objective.
This works for the entire contracted body, without choosing its vertices.
-/

open Set Module
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction

open Criterion Relations

variable {N d : ℕ} {a r η : ℝ} {P : Set (Space d)}

/-- Closed coordinate cube centered at the origin. -/
def cube0 (d : ℕ) (r : ℝ) : Set (Space d) := {x | ∀ i, |x i| ≤ r}

theorem cube0_mono {a b : ℝ} (h : a ≤ b) : cube0 d a ⊆ cube0 d b :=
  fun _ hx i => (hx i).trans h

theorem cube0_zero (h : 0 ≤ a) : (0 : Space d) ∈ cube0 d a :=
  fun i => by simpa using h

theorem cube0_neg {x : Space d} (hx : x ∈ cube0 d a) : -x ∈ cube0 d a := by
  intro i
  simp only [PiLp.neg_apply,abs_neg]
  exact hx i

/-- Normalization used in the Laurent construction. -/
structure Body (P : Set (Space d)) (r : ℝ) : Prop where
  conv : Convex ℝ P
  sym : ∀ x ∈ P, -x ∈ P
  inner : cube0 d r ⊆ P
  outer : P ⊆ cube0 d 1
  pos : 0 < r
  le : r ≤ 1

/-- Numerical choices for Section 3. First fix r, then η, then a. -/
structure Scale (N : ℕ) (r η a : ℝ) : Prop where
  npos : 0 < N
  eta : 0 < η
  small : η < 1
  apos : 0 < a
  size : 20 * a ≤ η * r
  mesh : (N : ℝ)⁻¹ ≤ a
  exactHeight : ∃ n : ℤ, (n : ℝ) = N * a

theorem Scale.lt_eta (s : Scale N r η a) (hr : r ≤ 1) : 20*a ≤ η :=
  s.size.trans (mul_le_of_le_one_right s.eta.le hr)

theorem Scale.lt_r (s : Scale N r η a) (hr : 0 < r) : 20*a < r :=
  s.size.trans_lt (mul_lt_of_lt_one_left hr s.small)

theorem scaled_apply (N : ℕ) (m : Index d) (i : Fin d) :
    scaled N m i = (N : ℝ)⁻¹ * (m i : ℝ) := rfl

theorem scaled_zero (N : ℕ) : scaled N (0 : Index d) = 0 := (latticeMap N).map_zero

theorem axis_ne_zero (i : Fin d) : axis i ≠ 0 := by
  intro e
  have := congrFun e i
  simp at this

theorem scaled_axis_le (N : ℕ) (i j : Fin d) :
    |scaled N (axis i) j| ≤ (N : ℝ)⁻¹ := by
  rw [scaled_apply,axis_apply]
  split <;> simp [abs_of_nonneg]

/-- Rounding to the lattice on the chosen side of a real number. -/
theorem round_coord (hN : 0 < N) (x u : ℝ) :
    ∃ m : ℤ, |(N : ℝ)⁻¹ * m - x| ≤ (N : ℝ)⁻¹ ∧
      x*u ≤ ((N : ℝ)⁻¹ * m)*u := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  rcases le_total 0 u with hu | hu
  · let m := ⌈(N : ℝ)*x⌉
    have h₁ : x ≤ (N : ℝ)⁻¹ * m := (le_inv_mul_iff₀ hn).mpr (Int.le_ceil _)
    have h₂ : (N : ℝ)⁻¹ * m ≤ x + (N : ℝ)⁻¹ := by
      rw [inv_mul_le_iff₀ hn, mul_add, mul_inv_cancel₀ hn.ne']
      exact (Int.ceil_lt_add_one _).le
    exact ⟨m,by rw [abs_of_nonneg (sub_nonneg.mpr h₁)]; linarith,
      mul_le_mul_of_nonneg_right h₁ hu⟩
  · let m := ⌊(N : ℝ)*x⌋
    have h₁ : (N : ℝ)⁻¹ * m ≤ x := (inv_mul_le_iff₀ hn).mpr (Int.floor_le _)
    have h₂ : x - (N : ℝ)⁻¹ ≤ (N : ℝ)⁻¹ * m := by
      rw [le_inv_mul_iff₀ hn, mul_sub, mul_inv_cancel₀ hn.ne']
      exact (Int.sub_one_lt_floor _).le
    exact ⟨m,by rw [abs_of_nonpos (sub_nonpos.mpr h₁)]; linarith,
      mul_le_mul_of_nonpos_right h₁ hu⟩

theorem round_lattice (hN : 0 < N) (x u : Space d) :
    ∃ m : Index d, (∀ i, |scaled N m i - x i| ≤ (N : ℝ)⁻¹) ∧
      ⟪x,u⟫ ≤ ⟪scaled N m,u⟫ := by
  choose m hm hu using fun i => round_coord hN (x i) (u i)
  refine ⟨m,hm,?_⟩
  rw [PiLp.inner_apply,PiLp.inner_apply]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa [RCLike.inner_apply,mul_comm,scaled_apply] using hu i

/-- All candidate core points. -/
def core (N : ℕ) (P : Set (Space d)) (a : ℝ) : Set (Index d) :=
  {m | (∀ x ∈ cube0 d a, x + scaled N m ∈ P) ∧ ∀ i, |scaled N m i| < 1-a}

theorem Body.core_neg (B : Body P r) {m : Index d} (hm : m ∈ core N P a) :
    -m ∈ core N P a := by
  constructor
  · intro x hx
    have h := B.sym _ (hm.1 (-x) (cube0_neg hx))
    simpa [Relations.scaled_neg,add_comm] using h
  · intro i
    rw [Relations.scaled_neg,PiLp.neg_apply,abs_neg]
    exact hm.2 _

theorem Body.axis_mem (B : Body P r) (s : Scale N r η a) (i : Fin d) :
    axis i ∈ core N P a := by
  have h := s.lt_r B.pos
  have hr := B.le
  have ha := s.apos
  constructor
  · intro x hx
    apply B.inner
    intro j
    rw [PiLp.add_apply]
    exact (abs_add_le _ _).trans (by linarith [hx j, (scaled_axis_le N i j).trans s.mesh])
  · intro j
    linarith [(scaled_axis_le N i j).trans s.mesh]

/-- The box of radius r·η/4 around each point of (1-η/4)P lies in P. -/
theorem Body.contracted (B : Body P r) (hη : 0 < η) (hη' : η < 1)
    {x : Space d} (hx : x ∈ P) {y : Space d} (hy : y ∈ cube0 d (η/4*r)) :
    y + (1-η/4) • x ∈ P := by
  have h : (η/4)⁻¹ • y ∈ P := by
    refine B.inner (fun i => ?_)
    rw [PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (by positivity : 0 < (η/4)⁻¹),
      inv_mul_le_iff₀ (by positivity : 0 < η/4)]
    exact hy _
  have hh := B.conv h hx (by positivity : 0 ≤ η/4) (by linarith : 0 ≤ 1-η/4) (by ring)
  rwa [smul_inv_smul₀ (by positivity : η/4 ≠ 0)] at hh

theorem Body.core_approx (B : Body P r) (s : Scale N r η a)
    {x : Space d} (hx : x ∈ P) (u : Space d) :
    ∃ m ∈ core N P a, (1-η/4)*⟪x,u⟫ ≤ ⟪scaled N m,u⟫ := by
  obtain ⟨m,hm,he⟩ := round_lattice s.npos ((1-η/4) • x) u
  rw [real_inner_smul_left] at he
  refine ⟨m,⟨?_,?_⟩,he⟩
  · intro z hz
    have hh : z + scaled N m - (1-η/4) • x ∈ cube0 d (η/4*r) := by
      intro i
      rw [add_sub_assoc,PiLp.add_apply,PiLp.sub_apply]
      exact (abs_add_le _ _).trans (by linarith [hz i,(hm i).trans s.mesh,s.apos,s.size])
    simpa only [sub_add_cancel] using B.contracted s.eta s.small hx hh
  · intro i
    have h1 := (hm i).trans s.mesh
    have h2 : |((1-η/4) • x) i| ≤ 1-η/4 := by
      rw [PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (by linarith [s.small] : 0 ≤ 1-η/4)]
      exact mul_le_of_le_one_right (by linarith [s.small]) (B.outer hx i)
    have h3 := abs_add_le (scaled N m i - ((1-η/4) • x) i) (((1-η/4) • x) i)
    rw [sub_add_cancel] at h3
    linarith [s.lt_eta B.le,s.apos]

/-- Scaled integer points in a fixed bounded cube form a finite set. -/
theorem finite_scaled (hN : 0 < N) :
    {m : Index d | ∀ i, |scaled N m i| ≤ 1}.Finite := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  apply (Set.finite_Icc (a := fun _ : Fin d => -(N : ℤ)) (b := fun _ => (N : ℤ))).subset
  have h (m : Index d) (hm : ∀ i, |scaled N m i| ≤ 1) (i : Fin d) :
      -(N : ℤ) ≤ m i ∧ m i ≤ (N : ℤ) := by
    have h1 := hm i
    rw [scaled_apply,abs_mul,abs_of_pos (inv_pos.mpr hn),inv_mul_le_iff₀ hn,
      mul_one,abs_le] at h1
    exact_mod_cast h1
  exact fun m hm => ⟨fun i => (h m hm i).1,fun i => (h m hm i).2⟩

end RieszBases.Construction
