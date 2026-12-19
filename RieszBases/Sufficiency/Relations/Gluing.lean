module

public import RieszBases.Sufficiency.Relations.Directional
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Gluing Laurent division across directions

The dimension in Proposition 3.1 is at least three. In that dimension,
two supporting linear functionals have a common nonzero vector in their
kernels. Choosing its sign gives a two-segment proof of connectivity of
the visibility set of each coefficient in Step 2 of Lemma 3.2.
-/

open Filter Topology Set Module AddMonoidAlgebra

namespace RieszBases.Relations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A union of open linear half spaces meeting every antipodal pair
is connected in dimension at least three. -/
theorem preconnected_of_halfspaces (hd : 3 ≤ finrank ℝ E) {S : Set E}
    (hcover : ∀ u : E, u ≠ 0 → u ∈ S ∨ -u ∈ S)
    (hhalf : ∀ u ∈ S, ∃ l : E →ₗ[ℝ] ℝ, 0 < l u ∧ ∀ x, 0 < l x → x ∈ S) :
    IsPreconnected S := by
  apply isPreconnected_of_forall_pair
  intro u hu v hv
  obtain ⟨f, hfu, hf⟩ := hhalf u hu
  obtain ⟨g, hgv, hg⟩ := hhalf v hv
  have hn : LinearMap.ker (f.prod g) ≠ ⊥ := by
    intro he
    have h := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp he)
    rw [finrank_prod, finrank_self] at h
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hwf : f w = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hw)
  have hwg : g w = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hw)
  obtain ⟨z, hz, hzf, hzg⟩ : ∃ z ∈ S, f z = 0 ∧ g z = 0 := by
    rcases hcover w hw0 with h | h
    · exact ⟨w,h,hwf,hwg⟩
    · exact ⟨-w,h,by rw [map_neg, hwf, neg_zero],by rw [map_neg, hwg, neg_zero]⟩
  have seg (x : E) (l : E →ₗ[ℝ] ℝ) (hx : 0 < l x) (h0 : l z = 0)
      (hl : ∀ y, 0 < l y → y ∈ S) : segment ℝ x z ⊆ S := by
    rintro _ ⟨a,b,ha,_,hab,rfl⟩
    rcases ha.eq_or_lt with he | hp
    · have h1 : b = 1 := by linarith
      simpa [← he, h1] using hz
    · apply hl
      rw [map_add, map_smul, map_smul, h0, smul_zero, add_zero, smul_eq_mul]
      exact mul_pos hp hx
  have h₁ := right_mem_segment ℝ u z
  have h₂ := right_mem_segment ℝ v z
  exact ⟨_, union_subset (seg u f hfu hzf hf) (seg v g hgv hzg hg),
    Or.inl (left_mem_segment ℝ u z), Or.inr (left_mem_segment ℝ v z),
    IsPreconnected.union z h₁ h₂ (convex_segment (𝕜 := ℝ) u z).isPreconnected
      (convex_segment (𝕜 := ℝ) v z).isPreconnected⟩

omit [NormedSpace ℝ E] in
theorem locally_constant_on {S : Set E} (hs : IsPreconnected S) {A : Type*}
    (f : E → A) (hf : ∀ u ∈ S, ∀ᶠ v in 𝓝[S] u, f v = f u)
    {u v : E} (hu : u ∈ S) (hv : v ∈ S) : f u = f v := by
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  exact hs.constant (f := f) (fun x hx =>
    continuousWithinAt_const.congr_of_eventuallyEq (hf x hx) rfl) hu hv

variable {F M : Type*} [CommRing F] [AddCommGroup M]
  {p q U V : AddMonoidAlgebra F M} {w : M →+ ℝ} {a b k : ℝ}

/-- The exponent m is paired with the direction u by a linear functional. -/
def weightAt (L : M →+ (E →ₗ[ℝ] ℝ)) (u : E) : M →+ ℝ where
  toFun i := L i u
  map_zero' := by simp
  map_add' i j := by simp

theorem weightAt_apply (L : M →+ (E →ₗ[ℝ] ℝ)) (u : E) (i : M) :
    weightAt L u i = L i u := rfl

variable {L : M →+ (E →ₗ[ℝ] ℝ)} {h : E → ℝ} {η : ℝ} {y : E →ₗ[ℝ] ℝ}

/-- We record the support function by upper bounds and witnesses on both
supports. This is equivalent to taking the same Newton polytope. -/
structure NewtonPair (L : M →+ (E →ₗ[ℝ] ℝ)) (h : E → ℝ)
    (p q : AddMonoidAlgebra F M) : Prop where
  pos : ∀ u, u ≠ 0 → 0 < h u
  upperP : ∀ u, Below (weightAt L u) (h u) p
  upperQ : ∀ u, Below (weightAt L u) (h u) q
  topP : ∀ u, layer (weightAt L u) (h u) p ≠ 0
  topQ : ∀ u, layer (weightAt L u) (h u) q ≠ 0
  regular : ∀ u, RegularPair (layer (weightAt L u) (h u) p) (layer (weightAt L u) (h u) q)

theorem NewtonPair.maxQ (H : NewtonPair L h p q) (u : E) :
    ∃ i ∈ q.coeff.support, L i u = h u := by
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr (mt coeff_eq_zero.mp (H.topQ u))
  exact ⟨i, mem_layer.mp hi⟩

def visible (L : M →+ (E →ₗ[ℝ] ℝ)) (h : E → ℝ) (η : ℝ) (y : E →ₗ[ℝ] ℝ) (m : M) : Set E :=
  {u | η * h u - y u < L m u + h u}

theorem NewtonPair.cover (H : NewtonPair L h p q) (hη : η < 1)
    (y : E →ₗ[ℝ] ℝ) (m : M) {u : E} (hu : u ≠ 0) :
    u ∈ visible L h η y m ∨ -u ∈ visible L h η y m := by
  simp only [visible, mem_ofPred, map_neg]
  by_cases hs : 0 ≤ L m u + y u
  · left; nlinarith [mul_pos (sub_pos.mpr hη) (H.pos u hu)]
  · right; nlinarith [mul_pos (sub_pos.mpr hη) (H.pos (-u) (neg_ne_zero.mpr hu))]

theorem NewtonPair.connected (H : NewtonPair L h p q) (hd : 3 ≤ finrank ℝ E)
    (hη : η < 1) (y : E →ₗ[ℝ] ℝ) (m : M) :
    IsPreconnected (visible L h η y m) := by
  refine preconnected_of_halfspaces hd (fun _ => H.cover hη y m) ?_
  intro u hu
  obtain ⟨i,hi,he⟩ := H.maxQ u
  refine ⟨L m + y + (1 - η) • L i, ?_, ?_⟩
  · change η * h u - y u < L m u + h u at hu
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, he]
    linarith
  · intro x hx
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hx
    change η * h x - y x < L m x + h x
    have hle : L i x ≤ h x := H.upperQ x i hi
    linarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hη.le)]

/-- Strict support bounds on both corrected expressions force agreement
of the correcting polynomials at a visible monomial. -/
theorem coeff_eq_of_below [NoZeroDivisors F] [UniqueSums M]
    (hq : Below w a q) (ht : layer w a q ≠ 0)
    {A B : AddMonoidAlgebra F M} {m : M}
    (hA : ∀ i ∈ (U - q*A).coeff.support, w i < w m + a)
    (hB : ∀ i ∈ (U - q*B).coeff.support, w i < w m + a) :
    A.coeff m = B.coeff m := by
  classical
  by_contra he
  have hm : m ∈ (A-B).coeff.support := by
    rwa [Finsupp.mem_support_iff, coeff_sub, Finsupp.sub_apply, ne_eq, sub_eq_zero]
  have hne : A-B ≠ 0 := by intro h; simp [h] at hm
  obtain ⟨d,hd,hnd⟩ := exists_top w hne
  have hmul := (layer_mul hq hd).trans_ne (mul_ne_zero ht hnd)
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr (mt coeff_eq_zero.mp hmul)
  obtain ⟨hi',he'⟩ := mem_layer.mp hi
  rw [show q * (A-B) = (U - q*B) - (U - q*A) by ring, coeff_sub] at hi'
  have hlt : w i < w m + a :=
    (Finset.mem_union.mp (Finsupp.support_sub hi')).elim (hB i) (hA i)
  linarith [hd _ hm]


variable [FiniteDimensional ℝ E] [NoZeroDivisors F] [UniqueSums M]

/-- At each visible exponent the coefficient of a directional correction
is forced throughout a neighborhood. No continuity of the choice of
directional corrections is assumed. -/
theorem NewtonPair.local_coeff (H : NewtonPair L h p q)
    (W : E → AddMonoidAlgebra F M)
    (hW : ∀ u, Below (weightAt L u) (η * h u - y u) (U - q * W u))
    (m : M) (u : E) (hu : u ∈ visible L h η y m) :
    ∀ᶠ v in 𝓝[visible L h η y m] u, (W v).coeff m = (W u).coeff m := by
  obtain ⟨j,hj,hju⟩ := H.maxQ u
  change η * h u - y u < L m u + h u at hu
  have he : ∀ᶠ v in 𝓝 u, ∀ i ∈ (U - q * W u).coeff.support, L i v < L m v + L j v := by
    rw [eventually_all_finset]
    intro i hi
    have hc : Continuous fun v => L m v + L j v :=
      (L m).continuous_of_finiteDimensional.add (L j).continuous_of_finiteDimensional
    apply (L i).continuous_of_finiteDimensional.continuousAt.eventually_lt hc.continuousAt
    rw [hju]
    exact (hW u _ hi).trans_lt hu
  filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with v hv hev
  refine coeff_eq_of_below (U := U) (H.upperQ v) (H.topQ v) ?_ ?_
  · exact fun i hi => (hW v i hi).trans_lt hv
  · intro i hi
    exact (hev i hi).trans_le (add_le_add le_rfl (H.upperQ v j hj))

/-- The canonical correction has support inside the union of the supports
of two opposite directional corrections. -/
theorem NewtonPair.glue (H : NewtonPair L h p q) (hd : 3 ≤ finrank ℝ E) (hη : η < 1)
    (W : E → AddMonoidAlgebra F M)
    (hW : ∀ u, Below (weightAt L u) (η * h u - y u) (U - q * W u)) :
    ∃ Z : AddMonoidAlgebra F M, ∀ u,
      Below (weightAt L u) (η * h u - y u - h u) (Z - W u) := by
  classical
  have hnt : Nontrivial E := by
    by_contra! h
    have := finrank_zero_of_subsingleton (R := ℝ) (M := E)
    omega
  obtain ⟨e,he⟩ := exists_ne (0 : E)
  let A := fun m => e ∈ visible L h η y m
  let Z : AddMonoidAlgebra F M :=
    ⟨(W e).coeff.filter A + (W (-e)).coeff.filter (fun m => ¬ A m)⟩
  have hz (m : M) : Z.coeff m = if A m then (W e).coeff m else (W (-e)).coeff m := by
    simp only [Z, Finsupp.add_apply, Finsupp.filter_apply]
    by_cases h : A m <;> simp [h]
  refine ⟨Z, fun u m hm => ?_⟩
  by_contra! hineq
  have hu : u ∈ visible L h η y m := by
    change η * h u - y u < L m u + h u
    rw [weightAt_apply] at hineq
    linarith
  have heq : ∀ v ∈ visible L h η y m, (W v).coeff m = (W u).coeff m :=
    fun v hv => locally_constant_on (H.connected hd hη y m) (fun x => (W x).coeff m)
      (H.local_coeff W hW m) hv hu
  rw [Finsupp.mem_support_iff, coeff_sub, Finsupp.sub_apply, ne_eq, sub_eq_zero, hz] at hm
  split at hm
  next h => exact hm (heq e h)
  next h => exact hm (heq (-e) ((H.cover hη y m he).resolve_left h))

end RieszBases.Relations
