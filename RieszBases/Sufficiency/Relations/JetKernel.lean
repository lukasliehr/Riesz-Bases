module

public import RieszBases.Sufficiency.Relations.Kernel

@[expose] public section

/-!
# The ideal detected by a single Laurent derivation

This completes the algebraic part of §3 without germs. Work in the
fraction field of the quotient by the prime differential ideal. The
free exponents are separated by an Euler weight, so their monomials
survive independently there. Recovering two coefficients then determines
the whole kernel.
-/

open AddMonoidAlgebra

namespace RieszBases.Relations

variable {F ι I τ : Type} [Field F] [CharZero F] [DecidableEq ι] [Fintype ι]
  [Fintype I] [Fintype τ] {α β : I → F} {v : I → Lattice ι}

/-- The algebraic data of one transverse direction. The two correction
directions a,b annihilate the free coordinates. The last weight w is
injective on the common kernel, and the leading minor is invertible. -/
structure Transverse (a b w : Lattice ι →+ F) (e : τ → ι) (p q : Laurent F ι) : Prop where
  inj : Function.Injective e
  card : Fintype.card ι = Fintype.card τ + 2
  freeA : ∀ t, a (axis (e t)) = 0
  freeB : ∀ t, b (axis (e t)) = 0
  weight : Set.InjOn w {m | a m = 0 ∧ b m = 0}
  nonsingular : aug (minor a b p q) ≠ 0

variable {a b w : Lattice ι →+ F} {e : τ → ι} {p q : Laurent F ι}

theorem Transverse.independent (H : Transverse a b w e p q)
    {K : Type} [Field K] [Algebra F K] (φ : Laurent F ι →ₐ[F] K)
    (hφ : ∀ f, φ f = 0 ↔ f ∈ flatIdeal a b w p q) :
    AlgebraicIndependent F (coords φ ∘ e) := by
  let S := {m | a m = 0 ∧ b m = 0}
  apply independent_of_free_support φ H.inj (S := S)
  · intro m
    constructor
    · simp only [exponent, map_sum, map_nsmul, H.freeA, smul_zero, Finset.sum_const_zero]
    · simp only [exponent, map_sum, map_nsmul, H.freeB, smul_zero, Finset.sum_const_zero]
  · intro f hs hf
    exact eq_zero_of_flat_supported a b w p q H.nonsingular
      (S := S) (fun _ h => h.1) (fun _ h => h.2) H.weight ((hφ f).mp hf) hs

theorem Parameters.jet_kernel (H : Parameters α β)
    (hT : Transverse a b w e (poly α v) (poly β v))
    (s : τ) {j : I} (hv : v j = axis (e s))
    (hreg : RegularPair (restrictAxis F (e s) (poly α v)) (restrictAxis F (e s) (poly β v)))
    (f : Laurent F ι) (hf : f ∈ flatIdeal a b w (poly α v) (poly β v)) :
    ∃ U V, f = poly α v * U + poly β v * V := by
  let J := flatIdeal a b w (poly α v) (poly β v)
  let A := Laurent F ι ⧸ J
  let K := FractionRing A
  let φ : Laurent F ι →ₐ[F] K :=
    (IsScalarTower.toAlgHom F A K).comp (Ideal.Quotient.mkₐ F J)
  have hφ (x : Laurent F ι) : φ x = 0 ↔ x ∈ J := by
    change algebraMap A K (Ideal.Quotient.mk J x) = 0 ↔ _
    rw [← map_zero (algebraMap A K), (IsFractionRing.injective A K).eq_iff,
      Ideal.Quotient.eq_zero_iff_mem]
  have hchar : CharZero K := by
    refine ⟨fun m n h => ?_⟩
    apply Nat.cast_injective (R := F)
    apply (algebraMap F K).injective
    rwa [map_natCast,map_natCast]
  exact H.kernel_of_free φ ((hφ _).mpr (left_flat _ _ _ _ _ (poly_aug _ _)))
    ((hφ _).mpr (right_flat _ _ _ _ _ (poly_aug _ _)))
    e hT.card (hT.independent φ hφ) s hv hreg f ((hφ _).mpr hf)

end RieszBases.Relations
