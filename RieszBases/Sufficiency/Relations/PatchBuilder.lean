module

public import RieszBases.Sufficiency.Relations.Locus

@[expose] public section

/-!
# From a finite exponent configuration to a frequency patch

This is the interface between Step 1 and Steps 2–5 of Proposition 3.1.
All geometric assumptions concern real points, without a fiber shift.
The result is `Criterion.Patch`, including simultaneous nonvanishing,
the first-derivative lifting condition, and the precise kernel at every
representative, not just almost every representative.
-/

open Filter Topology AddMonoidAlgebra
open scoped InnerProductSpace RealInnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Relations

open Criterion

variable {N d : ℕ} {I J : Type} {P A Z : Set (Space d)}

/-- Pair the scaled lattice with the space of directions. -/
def latticePair (N : ℕ) : Index d →+ (Space d →ₗ[ℝ] ℝ) where
  toFun i := (innerSL ℝ (scaled N i)).toLinearMap
  map_zero' := by
    refine LinearMap.ext fun u => ?_
    change ⟪scaled N (0 : Index d),u⟫ = (0 : ℝ)
    rw [show scaled N (0 : Index d) = 0 from (latticeMap N).map_zero,inner_zero_left]
  map_add' i j := by
    refine LinearMap.ext fun u => ?_
    change ⟪scaled N (i+j),u⟫ = ⟪scaled N i,u⟫ + ⟪scaled N j,u⟫
    rw [show scaled N (i+j) = scaled N i + scaled N j from (latticeMap N).map_add _ _,inner_add_left]

def shiftForm (y : Space d) : Space d →ₗ[ℝ] ℝ := (innerSL ℝ y).toLinearMap

def hullBounds (h : Space d → ℝ) (t : ℝ) : Set (Space d) := {x | ∀ u, ⟪x,u⟫ ≤ t * h u}

theorem inBody_iff {K : Type} [Field K] (h : Space d → ℝ) (t : ℝ)
    (y : Space d) (X : Laurent K (Fin d)) :
    InBody (latticePair N) h t (shiftForm y) X ↔
      Supported (fibre N (hullBounds h t) y) X := by
  constructor
  · intro hb i hi u
    change ⟪y + scaled N i, u⟫ ≤ t * h u
    rw [inner_add_left, add_comm, ← le_sub_iff_add_le]
    exact hb u i hi
  · intro hs u i hi
    have hh : ⟪y + scaled N i, u⟫ ≤ t * h u := hs i hi u
    rw [inner_add_left, add_comm, ← le_sub_iff_add_le] at hh
    exact hh

/-- Two isolated extreme exponents for one of the defining half-spaces of A. -/
structure Peak (N : ℕ) (v : I → Index d) (n : Space d) (a : ℝ)
    (D Z : Set (Space d)) where
  i : I
  j : I
  ne : i ≠ j
  c : ℝ
  pos : 0 < c
  top₁ : ⟪scaled N (v i),n⟫ = c
  top₂ : ⟪scaled N (v j),n⟫ = c
  le : ∀ t, ⟪scaled N (v t),n⟫ ≤ c
  only : ∀ t, ⟪scaled N (v t),n⟫ = c → t = i ∨ t = j
  sep : ∀ r ∈ D, ∀ s ∈ D, scaled N (v i) + r ≠ scaled N (v j) + s
  out₁ : ∀ x ∈ D, a < ⟪x,n⟫ → scaled N (v i) + x ∉ Z
  out₂ : ∀ x ∈ D, a < ⟪x,n⟫ → scaled N (v j) + x ∉ Z

theorem scaled_add (N : ℕ) (m l : Index d) :
    scaled N (m+l) = scaled N m + scaled N l := (latticeMap N).map_add _ _

theorem shifted_add (N : ℕ) (y : Space d) (m l : Index d) :
    scaled N m + (y + scaled N l) = y + scaled N (m+l) := by
  rw [scaled_add,add_left_comm]

theorem Peak.shift {v : I → Index d} {n : Space d} {a : ℝ} {D : Set (Space d)}
    (H : Peak N v n a D Z) (y : Space d) :
    Nonempty (CapSites v (weightAt (latticePair N) n) (a - ⟪y,n⟫) (fibre N D y) (fibre N Z y)) := by
  exact ⟨{
    i := H.i
    j := H.j
    ne := H.ne
    a := H.c
    pos := H.pos
    top₁ := H.top₁
    top₂ := H.top₂
    le := H.le
    only := H.only
    sep := by
      intro m hm l hl h
      apply H.sep (y + scaled N m) hm (y + scaled N l) hl
      rw [shifted_add, shifted_add,h]
    out₁ := by
      intro m hm ht
      have h : a < ⟪y + scaled N m,n⟫ := by
        rw [inner_add_left,add_comm,← sub_lt_iff_lt_add]
        exact ht
      have h' := H.out₁ _ hm h
      rw [shifted_add] at h'
      exact h'
    out₂ := by
      intro m hm ht
      have h : a < ⟪y + scaled N m,n⟫ := by
        rw [inner_add_left,add_comm,← sub_lt_iff_lt_add]
        exact ht
      have h' := H.out₂ _ hm h
      rw [shifted_add] at h'
      exact h'
  }⟩

/-- The complete geometric input. h is the support function of the hull
of the exponents. The larger support set Z is needed for subsequent cuts. -/
structure Configuration (N : ℕ) (P A Z : Set (Space d)) (I J : Type) where
  v : I → Index d
  inj : Function.Injective v
  nz : ∀ i, v i ≠ 0
  neg : ∀ i, ∃ j, v j = -v i
  axes : ∀ k, ∃ i, v i = axis k
  h : Space d → ℝ
  hpos : ∀ u, u ≠ 0 → 0 < h u
  upper : ∀ u t, ⟪scaled N (v t),u⟫ ≤ h u
  attains : ∀ u, ∃ t, ⟪scaled N (v t),u⟫ = h u
  η : ℝ
  lt : η < 1
  n : J → Space d
  a : J → ℝ
  defA : ∀ x, x ∈ A ↔ ∀ j, ⟪x,n j⟫ ≤ a j
  small : A ⊆ hullBounds h η
  large : Z ⊆ hullBounds h (1+η)
  subset : A ⊆ P
  safe : ∀ i, ∀ x ∈ A, x + scaled N (v i) ∈ P
  peaks : ∀ j, Nonempty (Peak N v (n j) (a j) (hullBounds h η) Z)

variable [Fintype I]

theorem Configuration.safe_poly (G : Configuration N P A Z I J)
    {F : Type} [Field F] [CharZero F] [Algebra F ℂ] (α : I → F) :
    ∀ m ∈ (extendCoeffs ℂ (poly α G.v)).coeff.support, ∀ x ∈ A, x + scaled N m ∈ P := by
  classical
  intro m hm x hx
  by_cases hz : m = 0
  · rw [hz,show scaled N (0 : Index d) = 0 from (latticeMap N).map_zero,add_zero]
    exact G.subset hx
  by_cases h : ∃ i, G.v i = m
  · obtain ⟨i,rfl⟩ := h
    exact G.safe i x hx
  push Not at h
  exfalso
  apply Finsupp.mem_support_iff.mp hm
  rw [extendCoeffs_apply,poly_eq,coeff_sum,Finsupp.finsetSum_apply]
  have he (i : I) : (single (G.v i) (α i) - single 0 (α i)).coeff m = 0 := by
    simp [h i,Ne.symm hz]
  simp only [he,Finset.sum_const_zero,map_zero]

/-- Proposition 3.1 with the exact interface consumed by §4. -/
theorem Configuration.patch (G : Configuration N P A Z I J) (hd : 3 ≤ d) (hN : 0 < N) :
    Nonempty (Patch N P A Z) := by
  classical
  let k : Fin d := ⟨0,by omega⟩
  let l : Fin d := ⟨1,by omega⟩
  let r : Fin d := ⟨2,by omega⟩
  obtain ⟨F,S,hv,hs⟩ := exists_system G.v G.inj G.nz G.neg G.axes k l r
    (by simp [k,l]) (by simp [k,r]) (by simp [l,r])
  have hneg : ∀ i, ∃ j, S.v j = -S.v i := hv.symm ▸ G.neg
  refine ⟨{ locus := S.locus N, p := S.P, q := S.Q,
            zero := ?_, surj := fun _ hx => System.locus_surjective hs hneg hx,
            supportP := ?_, supportQ := ?_, kernel := ?_,
            joint := System.locus_joint hs hneg hN }⟩
  · intro x hx
    refine ⟨hx.1,?_⟩
    rw [← evalRing_apply,S.eval_conj hs hneg,hx.1,map_zero]
  · unfold System.P System.p
    rw [hv]
    exact G.safe_poly S.α
  · unfold System.Q System.q
    rw [hv]
    exact G.safe_poly S.β
  · intro y f hZ hf
    have hf' := System.locus_flat hs hneg hN f hf
    refine S.supported_kernel (L := latticePair N) (h := G.h) (y := shiftForm y)
      (D := fibre N (hullBounds G.h G.η) y) (by rwa [finrank_euclideanSpace_fin])
      G.lt G.hpos ?_ ?_ (fun j => weightAt (latticePair N) (G.n j))
      (fun j => G.a j - ⟪y,G.n j⟫) ?_ ?_ ?_ ?_ ?_ f hZ hf'
    · rw [hv]; exact G.upper
    · rw [hv]; exact G.attains
    · intro m
      change y + scaled N m ∈ A ↔ _
      rw [G.defA]
      exact forall_congr' fun j => by
        rw [inner_add_left,add_comm,← le_sub_iff_add_le]
        rfl
    · exact fun X => (inBody_iff G.h G.η y X).mp
    · exact fun X hx => (inBody_iff G.h G.η y X).mpr (hx.mono fun _ h => G.small h)
    · rw [hv]
      intro j
      obtain ⟨H⟩ := G.peaks j
      exact H.shift y
    · exact fun X hx => (inBody_iff G.h _ y X).mpr (hx.mono fun _ h => G.large h)

end RieszBases.Relations
