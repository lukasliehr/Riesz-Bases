module

public import RieszBases.Sufficiency.Relations.Euler
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Scalar extension of the bounded kernel and its jets

For a field extension C/F, every polynomial over C is a finite sum of
scalar multiples of its coefficientwise F-linear projections. We prove
this by removing one exponent at a time. This gives descent for supported
representations by p,q without choosing any infinite Taylor matrix.
-/

open Module AddMonoidAlgebra

namespace RieszBases.Relations

variable {F C M : Type*} [Field F] [Field C] [Algebra F C] [AddCommGroup M]

/-- Change from the coefficient field F to C. -/
noncomputable def extendCoeffs (C : Type*) [Field C] [Algebra F C] :
    AddMonoidAlgebra F M →+* AddMonoidAlgebra C M :=
  mapRingHom M (algebraMap F C)

noncomputable def extendWeight (C : Type*) [Field C] [Algebra F C] (w : M →+ F) : M →+ C :=
  (algebraMap F C).toAddMonoidHom.comp w

/-- Apply a linear functional to all coefficients. -/
noncomputable def projectCoeffs (l : C →ₗ[F] F) :
    AddMonoidAlgebra C M →+ AddMonoidAlgebra F M where
  toFun := AddMonoidAlgebra.map l.toAddMonoidHom
  map_zero' := AddMonoidAlgebra.map_zero _
  map_add' := AddMonoidAlgebra.map_add _

variable (l : C →ₗ[F] F) (p q : AddMonoidAlgebra F M) (X : AddMonoidAlgebra C M)

@[simp] theorem extendCoeffs_apply (i : M) :
    (extendCoeffs C p).coeff i = algebraMap F C (p.coeff i) := rfl

omit [AddCommGroup M] in
@[simp] theorem projectCoeffs_apply (i : M) :
    (projectCoeffs l X).coeff i = l (X.coeff i) := rfl

theorem projectCoeffs_mul :
    projectCoeffs l (extendCoeffs C p * X) = p * projectCoeffs l X := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, add_mul, map_add, hx, hy, add_mul]
  | single i c =>
    refine AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_)
    rw [projectCoeffs_apply, extendCoeffs, mapRingHom_single, coeff_single_mul_apply,
      coeff_single_mul_apply, projectCoeffs_apply, ← Algebra.smul_def, map_smul, smul_eq_mul]

theorem projectCoeffs_aug : aug (projectCoeffs l X) = l (aug X) := by
  induction X using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single i c =>
    change aug (AddMonoidAlgebra.map l.toAddMonoidHom (single i c)) = _
    rw [map_single, aug_single, aug_single]
    rfl

theorem extend_euler (w : M →+ F) :
    euler (extendWeight C w) (extendCoeffs C p) = extendCoeffs C (euler w p) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
  rw [euler_apply, extendCoeffs_apply, extendCoeffs_apply, euler_apply, map_mul]
  rfl

theorem project_euler (w : M →+ F) :
    projectCoeffs l (euler (extendWeight C w) X) = euler w (projectCoeffs l X) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
  rw [euler_apply, projectCoeffs_apply, projectCoeffs_apply, euler_apply]
  change l (algebraMap F C (w i) * X.coeff i) = _
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

theorem extend_minor (a b : M →+ F) :
    minor (extendWeight C a) (extendWeight C b) (extendCoeffs C p) (extendCoeffs C q) =
      extendCoeffs C (minor a b p q) := by
  simp only [minor, extend_euler, map_sub, map_mul]

theorem project_tangent (a b w : M →+ F) :
    projectCoeffs l (tangent (extendWeight C a) (extendWeight C b) (extendWeight C w)
      (extendCoeffs C p) (extendCoeffs C q) X) =
    tangent a b w p q (projectCoeffs l X) := by
  simp only [tangent_apply, extend_minor, map_add, projectCoeffs_mul, project_euler]

theorem project_flat (a b w : M →+ F)
    (hx : X ∈ flatIdeal (extendWeight C a) (extendWeight C b) (extendWeight C w)
      (extendCoeffs C p) (extendCoeffs C q)) :
    projectCoeffs l X ∈ flatIdeal a b w p q := by
  let D := tangent (extendWeight C a) (extendWeight C b) (extendWeight C w)
    (extendCoeffs C p) (extendCoeffs C q)
  have he (n : ℕ) : (tangent a b w p q)^[n] (projectCoeffs l X) = projectCoeffs l (D^[n] X) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' D, ih, ← project_tangent]
  apply (Differential.mem_flat _ _).mpr
  intro n
  rw [he, projectCoeffs_aug, (D.mem_flat aug).mp hx n, map_zero]

variable {S : Set M}

theorem Supported.project (hx : Supported S X) : Supported S (projectCoeffs l X) := by
  intro i hi
  by_contra hn
  have hh := Finsupp.mem_support_iff.mp hi
  rw [projectCoeffs_apply, hx.outside hn, map_zero] at hh
  exact hh rfl

theorem Supported.extend_mul (hp : Supported S p) (c : C) :
    Supported S (single 0 c * extendCoeffs C p) := by
  intro i hi
  by_contra hn
  have hh := Finsupp.mem_support_iff.mp hi
  rw [coeff_single_mul_apply, neg_zero, zero_add, extendCoeffs_apply, hp.outside hn,
    map_zero, mul_zero] at hh
  exact hh rfl

/-- A linear system of equations over F may be tested on every F-linear
projection of the coefficient vector. This is the finite-support argument
even when C has infinite dimension over F. -/
theorem of_projectCoeffs {P : AddMonoidAlgebra C M → Prop}
    (hzero : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hproj : ∀ (l : C →ₗ[F] F) (c : C), P (single 0 c * extendCoeffs C (projectCoeffs l X))) :
    P X := by
  classical
  induction hs : X.coeff.support using Finset.strongInductionOn generalizing X with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · rwa [coeff_eq_zero.mp (Finsupp.support_eq_empty.mp (hs.trans h))]
    obtain ⟨i,hi⟩ := h
    have hne := Finsupp.mem_support_iff.mp (show i ∈ X.coeff.support by rwa [hs])
    obtain ⟨l,hl⟩ := Projective.exists_dual_eq_one F hne
    let c := X.coeff i
    let Z := single 0 c * extendCoeffs C (projectCoeffs l X)
    let Y := X - Z
    have hY (m : M) : Y.coeff m = X.coeff m - c * algebraMap F C (l (X.coeff m)) := by
      unfold Y Z
      rw [coeff_sub, Finsupp.sub_apply, coeff_single_mul_apply, neg_zero, zero_add,
        extendCoeffs_apply, projectCoeffs_apply]
    have hsub : Y.coeff.support ⊂ s := by
      constructor
      · intro m hm
        rw [← hs]
        by_contra hn
        have h1 := Finsupp.mem_support_iff.mp hm
        rw [hY, Finsupp.notMem_support_iff.mp hn, map_zero, map_zero, mul_zero,
          sub_zero] at h1
        exact h1 rfl
      · intro hle
        have h1 := Finsupp.mem_support_iff.mp (hle hi)
        rw [hY, hl, map_one, mul_one] at h1
        exact h1 (sub_self _)
    have hpy (g : C →ₗ[F] F) (d : C) : P (single 0 d * extendCoeffs C (projectCoeffs g Y)) := by
      have he : projectCoeffs g Y = projectCoeffs (g - g c • l) X := by
        refine AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_)
        rw [projectCoeffs_apply, projectCoeffs_apply, hY, map_sub, mul_comm c, ← Algebra.smul_def,
          map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
      rw [he]
      exact hproj _ _
    have hh := ih _ hsub Y hpy rfl
    have he : Y + Z = X := sub_add_cancel _ _
    exact he ▸ hadd Y Z hh (hproj l c)


/-- Lift existence of a support-controlled representation to the extension. -/
theorem lift_solution
    (hs : ∀ l : C →ₗ[F] F, ∃ U V, Supported S U ∧ Supported S V ∧
      projectCoeffs l X = p * U + q * V) :
    ∃ U V, Supported S U ∧ Supported S V ∧ X = extendCoeffs C p * U + extendCoeffs C q * V := by
  refine of_projectCoeffs (F := F) X (P := fun Y =>
    ∃ U V, Supported S U ∧ Supported S V ∧ Y = extendCoeffs C p * U + extendCoeffs C q * V)
    ?_ ?_ ?_
  · have hz : Supported S (0 : AddMonoidAlgebra C M) := fun i h => by simp at h
    exact ⟨0,0,hz,hz,by simp⟩
  · rintro _ _ ⟨U,V,hu,hv,rfl⟩ ⟨U',V',hu',hv',rfl⟩
    exact ⟨U+U',V+V',hu.add hu',hv.add hv',by ring⟩
  · intro l c
    obtain ⟨U,V,hu,hv,he⟩ := hs l
    refine ⟨_,_,hu.extend_mul _ c,hv.extend_mul _ c,?_⟩
    rw [he, map_add, map_mul, map_mul]
    ring

theorem eq_zero_of_all_projections
    (h : ∀ l : C →ₗ[F] F, projectCoeffs l X = 0) : X = 0 := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
  rw [coeff_zero, Finsupp.zero_apply]
  apply (forall_dual_apply_eq_zero_iff F _).mp
  intro l
  rw [← projectCoeffs_apply l, h, coeff_zero, Finsupp.zero_apply]

/-- Lift uniqueness without needing coprimality in the larger coefficient ring. -/
theorem lift_kernel (h : ∀ U V, Supported S U → Supported S V →
    p * U + q * V = 0 → U = 0 ∧ V = 0)
    {Y : AddMonoidAlgebra C M} (hX : Supported S X) (hY : Supported S Y)
    (he : extendCoeffs C p * X + extendCoeffs C q * Y = 0) : X = 0 ∧ Y = 0 := by
  have hp (l : C →ₗ[F] F) : projectCoeffs l X = 0 ∧ projectCoeffs l Y = 0 := by
    have hh := congrArg (projectCoeffs l) he
    rw [map_add, projectCoeffs_mul, projectCoeffs_mul, map_zero] at hh
    exact h _ _ (hX.project l) (hY.project l) hh
  exact ⟨eq_zero_of_all_projections X (fun l => (hp l).1),
    eq_zero_of_all_projections Y (fun l => (hp l).2)⟩

end RieszBases.Relations
