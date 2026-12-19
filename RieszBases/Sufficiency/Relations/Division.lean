module

public import RieszBases.Sufficiency.Relations.Gluing

@[expose] public section

/-!
# Support-controlled Laurent division (Lemma 3.2)

The lattice is parameterized by M, with pairing L m u. For the paper
use M = ℤ^d and L m u = ⟪m/N,u⟫. The shape λR-y is expressed through
its supporting inequalities, so this statement also applies to a
non-integral translate y. The only assumption on the initial forms
is the syzygy consequence of relative primality.
-/

open Module AddMonoidAlgebra

namespace RieszBases.Relations

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CommRing F] [AddCommGroup M]
  {p q U V U' V' f : AddMonoidAlgebra F M} {L : M →+ (E →ₗ[ℝ] ℝ)}
  {h : E → ℝ} {η : ℝ} {y : E →ₗ[ℝ] ℝ}

/-- The supporting inequalities of the translate ηR - y. -/
def InBody (L : M →+ (E →ₗ[ℝ] ℝ)) (h : E → ℝ) (η : ℝ) (y : E →ₗ[ℝ] ℝ)
    (U : AddMonoidAlgebra F M) : Prop :=
  ∀ u, Below (weightAt L u) (η * h u - y u) U

theorem InBody.add (hU : InBody L h η y U) (hV : InBody L h η y V) :
    InBody L h η y (U + V) := fun u => (hU u).add (hV u)

theorem InBody.sub (hU : InBody L h η y U) (hV : InBody L h η y V) :
    InBody L h η y (U - V) := fun u => (hU u).sub (hV u)

/-- At the zero functional the initial forms are p and q themselves. -/
theorem NewtonPair.regular_zero (H : NewtonPair L h p q) : RegularPair p q := by
  obtain ⟨i,_,hi⟩ := H.maxQ 0
  rw [map_zero] at hi
  have he (A : AddMonoidAlgebra F M) : layer (weightAt L 0) (h 0) A = A := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
    rw [layer_apply, weightAt_apply, map_zero, ite_eq_left hi]
  have h0 := H.regular 0
  rwa [he, he] at h0

theorem InBody.mul_left (hp : ∀ u, Below (weightAt L u) (h u) p)
    (hU : InBody L h η y U) : InBody L h (1+η) y (p * U) :=
  fun u => ((hp u).mul (hU u)).mono (by linarith)

theorem NewtonPair.forward (H : NewtonPair L h p q)
    (hU : InBody L h η y U) (hV : InBody L h η y V) :
    InBody L h (1+η) y (p * U + q * V) :=
  (hU.mul_left H.upperP).add (hV.mul_left H.upperQ)

variable [NoZeroDivisors F] [UniqueSums M]

/-- A syzygy with both factors in the smaller body vanishes. -/
theorem NewtonPair.kernel (H : NewtonPair L h p q) (e : E) (he : e ≠ 0) (hη : η < 1)
    (hU : InBody L h η y U) (hrel : p * U + q * V = 0) :
    U = 0 ∧ V = 0 := by
  obtain ⟨W, rfl, rfl⟩ := H.regular_zero _ _ hrel
  have hW : W = 0 := by
    by_contra hn
    obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr (mt coeff_eq_zero.mp hn)
    obtain ⟨u,hu⟩ : ∃ u, u ∈ visible L h η y i := by
      rcases H.cover hη y i he with h | h
      · exact ⟨_,h⟩
      · exact ⟨_,h⟩
    change η * h u - y u < L i u + h u at hu
    have := below_of_mul (H.upperQ u) (H.topQ u) (hU u) i hi
    rw [weightAt_apply] at this
    linarith
  simp [hW]

theorem NewtonPair.unique (H : NewtonPair L h p q) (e : E) (he : e ≠ 0) (hη : η < 1)
    (hU : InBody L h η y U) (hU' : InBody L h η y U')
    (hrel : p * U + q * V = p * U' + q * V') :
    U = U' ∧ V = V' := by
  have hd : p * (U-U') + q * (V-V') = 0 := by
    rw [mul_sub, mul_sub, sub_add_sub_comm, hrel, sub_self]
  obtain ⟨hu,hv⟩ := H.kernel e he hη (hU.sub hU') hd
  exact ⟨sub_eq_zero.mp hu, sub_eq_zero.mp hv⟩

variable [FiniteDimensional ℝ E]

/-- The corrected solution works simultaneously in every direction. -/
theorem NewtonPair.correct (H : NewtonPair L h p q) (hd : 3 ≤ finrank ℝ E)
    (hη : η < 1) (hf : InBody L h (1+η) y (p * U + q * V)) :
    ∃ Z, InBody L h η y (U - q * Z) ∧ InBody L h η y (V + p * Z) := by
  have hdir (u : E) := directional_division (H.upperP u) (H.upperQ u) (H.regular u)
    ((hf u).mono (show (1+η)*h u - y u ≤ h u + (η*h u - y u) by linarith))
  choose W hW₁ hW₂ using hdir
  obtain ⟨Z,hZ⟩ := H.glue hd hη W hW₁
  refine ⟨Z, fun u => ?_, fun u => ?_⟩
  · have hb := ((H.upperQ u).mul (hZ u)).mono
      (show h u + (η * h u - y u - h u) ≤ η * h u - y u by linarith)
    rw [show U - q * Z = (U - q*W u) - q*(Z-W u) by ring]
    exact (hW₁ u).sub hb
  · have hb := ((H.upperP u).mul (hZ u)).mono
      (show h u + (η * h u - y u - h u) ≤ η * h u - y u by linarith)
    rw [show V + p * Z = (V + p*W u) + p*(Z-W u) by ring]
    exact (hW₂ u).add hb

/-- Lemma 3.2, including uniqueness. The condition η > 0 is unnecessary
for the version stated in terms of supporting inequalities. -/
theorem NewtonPair.division (H : NewtonPair L h p q) (hd : 3 ≤ finrank ℝ E)
    (hη : η < 1) (hf : InBody L h (1+η) y f) (hi : ∃ U V, f = p * U + q * V) :
    ∃! UV : AddMonoidAlgebra F M × AddMonoidAlgebra F M,
      InBody L h η y UV.1 ∧ InBody L h η y UV.2 ∧ f = p * UV.1 + q * UV.2 := by
  obtain ⟨A,B,rfl⟩ := hi
  obtain ⟨Z,hz₁,hz₂⟩ := H.correct hd hη hf
  have hnt : Nontrivial E := by
    by_contra! h
    have := finrank_zero_of_subsingleton (R := ℝ) (M := E)
    omega
  obtain ⟨e,he⟩ := exists_ne (0 : E)
  refine ⟨(A - q*Z, B + p*Z), ⟨hz₁,hz₂,(correction_eq p q A B Z).symm⟩, ?_⟩
  rintro ⟨U,V⟩ ⟨hU,_,huv⟩
  obtain ⟨h₁,h₂⟩ := H.unique e he hη hU hz₁ (huv.symm.trans (correction_eq p q A B Z).symm)
  exact Prod.ext h₁ h₂

end RieszBases.Relations
