module

public import RieszBases.Sufficiency.Relations.Weights

@[expose] public section

/-!
# Algebraic part of the frequency patch (Proposition 3.1)

The first result gives the unrestricted kernel of the jets in the
coefficient field and the extension field. The second gives exactly
the two small support multipliers required in the folding criterion.
No topology on the field of coefficients is used.
-/

open Module AddMonoidAlgebra

namespace RieszBases.Relations

variable {F C ι I : Type} [Field F] [CharZero F] [Field C] [CharZero C] [Algebra F C]
  [DecidableEq ι] [Fintype ι] [Fintype I]

/-- Three distinct coordinate indices, an injective list of nonzero
exponents containing the positive coordinate vectors, and generic parameters.
The negative indices are used in the choice of a real direction later. -/
structure System (F ι I : Type) [Field F] [CharZero F] [DecidableEq ι] where
  α : I → F
  β : I → F
  gen : Parameters α β
  v : I → Lattice ι
  inj : Function.Injective v
  nz : ∀ i, v i ≠ 0
  σ : ι → I
  τ : ι → I
  plus : ∀ i, v (σ i) = axis i
  minus : ∀ i, v (τ i) = -axis i
  k : ι
  l : ι
  r : ι
  kl : k ≠ l
  kr : k ≠ r
  lr : l ≠ r

namespace System

variable (S : System F ι I)

noncomputable def p := poly S.α S.v
noncomputable def q := poly S.β S.v

omit [Fintype I] [Fintype ι] in
noncomputable def a := coordW F S.k
omit [Fintype I] [Fintype ι] in
noncomputable def b := coordW F S.l
noncomputable def w := separating S.α S.β S.σ S.τ

noncomputable def deriv (C : Type) [Field C] [Algebra F C] : Differential (Laurent C ι) :=
  tangent (extendWeight C S.a) (extendWeight C S.b) (extendWeight C S.w)
    (extendCoeffs C S.p) (extendCoeffs C S.q)

theorem kernel_base (f : Laurent F ι) (hf : f ∈ flatIdeal S.a S.b S.w S.p S.q) :
    ∃ U V, f = S.p * U + S.q * V := by
  let e := fun i : {i : ι // i ≠ S.k ∧ i ≠ S.l} => (i : ι)
  have ht := S.gen.transverse S.σ S.τ S.plus S.kl
  let s : {i : ι // i ≠ S.k ∧ i ≠ S.l} := ⟨S.r, S.kr.symm, S.lr.symm⟩
  have hr := S.gen.restrict_regular (S.plus S.k) (S.plus S.l) S.kl.symm S.kr S.lr
  exact S.gen.jet_kernel (e := e) ht s (S.plus S.r) hr f hf

omit [CharZero C] in
theorem kernel_extension (f : Laurent C ι) (hf : f ∈ (S.deriv C).flat aug) :
    ∃ U V, f = extendCoeffs C S.p * U + extendCoeffs C S.q * V := by
  have h (l : C →ₗ[F] F) :
      ∃ U V, Supported Set.univ U ∧ Supported Set.univ V ∧
        projectCoeffs l f = S.p * U + S.q * V := by
    obtain ⟨U,V,he⟩ := S.kernel_base _ (project_flat l S.p S.q f S.a S.b S.w hf)
    exact ⟨U,V,fun _ _ => trivial,fun _ _ => trivial,he⟩
  obtain ⟨U,V,_,_,he⟩ := lift_solution S.p S.q f h
  exact ⟨_,_,he⟩

/-- At each finite selection stage use one point for all outstanding tests.
Taking a product works because the jet ideal is prime. -/
theorem simultaneous {X J : Type*} (test : X → Laurent C ι →+* C)
    (hp : ∀ x, test x (extendCoeffs C S.p) = 0)
    (hq : ∀ x, test x (extendCoeffs C S.q) = 0)
    (hvan : ∀ f, (∀ x, test x f = 0) → f ∈ (S.deriv C).flat aug)
    (T : Finset J) (f : J → Laurent C ι)
    (hn : ∀ i ∈ T, ∃ x, test x (f i) ≠ 0) :
    ∃ x, ∀ i ∈ T, test x (f i) ≠ 0 := by
  apply Differential.exists_nonvanishing _ _ T f test hvan
  intro i hi hh
  obtain ⟨x,hx⟩ := hn i hi
  obtain ⟨U,V,he⟩ := S.kernel_extension (f i) hh
  apply hx
  rw [he,map_add,map_mul,map_mul,hp,hq,zero_mul,zero_mul,zero_add]

end System

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The lattice conditions on the two special exponents of a coordinate facet.
The sets D,Z already include the shift by the negative fiber representative. -/
structure CapSites (v : I → Lattice ι) (w : Lattice ι →+ ℝ) (b : ℝ)
    (D Z : Set (Lattice ι)) where
  i : I
  j : I
  ne : i ≠ j
  a : ℝ
  pos : 0 < a
  top₁ : w (v i) = a
  top₂ : w (v j) = a
  le : ∀ t, w (v t) ≤ a
  only : ∀ t, w (v t) = a → t = i ∨ t = j
  sep : ∀ r ∈ D, ∀ s ∈ D, v i + r ≠ v j + s
  out₁ : ∀ m ∈ D, b < w m → v i + m ∉ Z
  out₂ : ∀ m ∈ D, b < w m → v j + m ∉ Z

variable {v : I → Lattice ι} {w : Lattice ι →+ ℝ} {b : ℝ} {D A Z : Set (Lattice ι)}

omit [DecidableEq ι] in
theorem CapSites.twoSites (H : CapSites v w b D Z) (α : I → F) :
    TwoSites w H.a (v H.i) (v H.j) (poly α v) := by
  classical
  refine ⟨poly_support H.pos.le H.le, fun m hm htop => ?_⟩
  by_contra! h
  have hn : m ≠ 0 := by intro h0; rw [h0,map_zero] at htop; exact H.pos.ne htop
  apply Finsupp.mem_support_iff.mp hm
  rw [poly_eq, coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : v i ≠ m := by
    intro he
    rcases H.only i (he.symm ▸ htop) with e | e
    · exact h.1 (he.symm.trans (congrArg v e))
    · exact h.2 (he.symm.trans (congrArg v e))
  simp [hi,hn.symm]

noncomputable def System.capPair (S : System F ι I) (H : CapSites S.v w b D Z) :
    CapPair w b D Z S.p S.q where
  a := H.a
  i := S.v H.i
  j := S.v H.j
  top₁ := H.top₁
  top₂ := H.top₂
  first := H.twoSites S.α
  second := H.twoSites S.β
  det := by
    unfold System.p System.q
    rw [poly_coeff S.inj _ (S.nz _), poly_coeff S.inj _ (S.nz _),
      poly_coeff S.inj _ (S.nz _), poly_coeff S.inj _ (S.nz _)]
    exact S.gen.det_ne H.ne
  sep := H.sep
  out₁ := H.out₁
  out₂ := H.out₂

omit [CharZero C] in
/-- The complete support estimate for the ideal of jets. -/
theorem System.supported_kernel (S : System F ι I) {L : Lattice ι →+ (E →ₗ[ℝ] ℝ)}
    {h : E → ℝ} {η : ℝ} {y : E →ₗ[ℝ] ℝ}
    (hd : 3 ≤ finrank ℝ E) (hη : η < 1)
    (hpos : ∀ u, u ≠ 0 → 0 < h u)
    (hub : ∀ u t, L (S.v t) u ≤ h u) (hmax : ∀ u, ∃ t, L (S.v t) u = h u)
    {J : Type} (ww : J → Lattice ι →+ ℝ) (bb : J → ℝ)
    (hA : ∀ m, m ∈ A ↔ ∀ i, ww i m ≤ bb i)
    (hD : ∀ X, InBody L h η y X → Supported D (F := F) X)
    (hsmall : ∀ X, Supported A (F := F) X → InBody L h η y X)
    (hcap : ∀ i, Nonempty (CapSites S.v (ww i) (bb i) D Z))
    (hlarge : ∀ X, Supported Z (F := F) X → InBody L h (1+η) y X)
    (f : Laurent C ι) (hs : Supported Z f) (hf : f ∈ (S.deriv C).flat aug) :
    ∃! UV : Laurent C ι × Laurent C ι, Supported A UV.1 ∧ Supported A UV.2 ∧
      f = extendCoeffs C S.p * UV.1 + extendCoeffs C S.q * UV.2 := by
  classical
  have hn : NewtonPair L h S.p S.q := S.gen.newton (S.plus S.k) (S.plus S.l) S.kl.symm hpos hub hmax
  have hsol (l : C →ₗ[F] F) : ∃ U V, Supported A U ∧ Supported A V ∧
      projectCoeffs l f = S.p * U + S.q * V := by
    have hh := hs.project l
    obtain ⟨⟨U,V⟩,he,_⟩ := hn.divide_shrink hd hη ww bb hA hD hsmall
      (fun i => (hcap i).map S.capPair) (hlarge _ hh) hh
      (S.kernel_base _ (project_flat l S.p S.q f S.a S.b S.w hf))
    exact ⟨U,V,he⟩
  obtain ⟨U,V,hu,hv,he⟩ := lift_solution S.p S.q f hsol
  refine ⟨(U,V),⟨hu,hv,he⟩,?_⟩
  rintro ⟨U',V'⟩ ⟨hu',hv',he'⟩
  have hnt : Nontrivial E := by
    by_contra! h
    have := finrank_zero_of_subsingleton (R := ℝ) (M := E)
    omega
  obtain ⟨e,he0⟩ := exists_ne (0 : E)
  have hsub {X Y : Laurent C ι} (hx : Supported A X) (hy : Supported A Y) :
      Supported A (X - Y) := by
    intro m hm
    rw [coeff_sub] at hm
    exact (Finset.mem_union.mp (Finsupp.support_sub hm)).elim (hx m) (hy m)
  have hzero : extendCoeffs C S.p * (U' - U) + extendCoeffs C S.q * (V' - V) = 0 := by
    rw [mul_sub,mul_sub,sub_add_sub_comm,← he,he',sub_self]
  obtain ⟨h₁,h₂⟩ := lift_kernel S.p S.q (U'-U)
    (fun _ _ h1 _ hr => hn.kernel e he0 hη (hsmall _ h1) hr) (hsub hu' hu) (hsub hv' hv) hzero
  exact Prod.ext (sub_eq_zero.mp h₁) (sub_eq_zero.mp h₂)

end RieszBases.Relations
