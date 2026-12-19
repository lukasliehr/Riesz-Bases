module

public import RieszBases.Necessity.Ridge.Pair
public import RieszBases.Necessity.Cutoff.Small
public import RieszBases.Necessity.Suspension.Word

@[expose] public section

/-!
# Comparing simultaneous polar exchanges

For pairs of words we test the difference after multiplication on the
right by any word followed by the first source projection. This condition
is preserved by products. Norm closure is taken only after constructing
the star algebra of such pairs.
-/

open Filter Topology Set
open scoped InnerProductSpace

noncomputable section

namespace RieszBases.Ridge

open Cancellation Suspension

def words {n : ℕ} (D : Data n) : StarSubalgebra ℂ (D.W →L[ℂ] D.W) where
  carrier := {A | D.Word A}
  algebraMap_mem' c := by rw [Algebra.algebraMap_eq_smul_one]; exact Data.Word.smul c .one
  zero_mem' := Data.Word.zero
  one_mem' := Data.Word.one
  mul_mem' := Data.Word.mul
  add_mem' := Data.Word.add
  star_mem' := Data.Word.adj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
set_option Elab.async false
variable (M W : StarSubalgebra ℂ ((H →L[ℂ] H))) (Ω : H) (E : (H →L[ℂ] H))

def TestDiff (X Y : (H →L[ℂ] H)) : Prop := ∀ T : H →L[ℂ] H, T ∈ W → Cancellation.Small M Ω ((X - Y) * T * E)

structure GoodPair (X Y : (H →L[ℂ] H)) : Prop where
  first : X ∈ W
  second : Y ∈ W
  diff : TestDiff M W Ω E X Y
  adj : TestDiff M W Ω E (star X) (star Y)

namespace GoodPair

variable {M W Ω E} {X Y A B : (H →L[ℂ] H)}

theorem diagonal (h : X ∈ W) : GoodPair M W Ω E X X := by
  refine ⟨h,h,?_,?_⟩ <;> intro T _ <;> simp only [sub_self, zero_mul] <;> exact Small.zero

theorem flip (h : GoodPair M W Ω E X Y) : GoodPair M W Ω E (star X) (star Y) where
  first := star_mem h.first
  second := star_mem h.second
  diff := h.adj
  adj := by rw [star_star,star_star]; exact h.diff

theorem add_diff (h : TestDiff M W Ω E X Y) (k : TestDiff M W Ω E A B) :
    TestDiff M W Ω E (X+A) (Y+B) := by
  intro T ht
  rw [show X+A-(Y+B) = (X-Y)+(A-B) by abel,add_mul,add_mul]
  exact (h T ht).add (k T ht)

theorem mul_diff (h : TestDiff M W Ω E X Y) (k : TestDiff M W Ω E A B)
    (hb : B ∈ W) : TestDiff M W Ω E (X*A) (Y*B) := by
  intro T ht
  have he : (X*A-Y*B)*T*E = X * ((A-B)*T*E) + (X-Y)*(B*T)*E := by noncomm_ring
  rw [he]
  exact ((k T ht).mul_left X).add (h (B*T) (mul_mem hb ht))

theorem add (h : GoodPair M W Ω E X Y) (k : GoodPair M W Ω E A B) :
    GoodPair M W Ω E (X+A) (Y+B) where
  first := add_mem h.first k.first
  second := add_mem h.second k.second
  diff := add_diff h.diff k.diff
  adj := by rw [star_add,star_add]; exact add_diff h.adj k.adj

theorem mul (h : GoodPair M W Ω E X Y) (k : GoodPair M W Ω E A B) :
    GoodPair M W Ω E (X*A) (Y*B) where
  first := mul_mem h.first k.first
  second := mul_mem h.second k.second
  diff := mul_diff h.diff k.diff k.second
  adj := by rw [star_mul,star_mul]; exact mul_diff k.adj h.adj (star_mem h.second)

theorem of_projection (hx : IsStarProjection X) (hy : IsStarProjection Y)
    (wx : X ∈ W) (wy : Y ∈ W) (h : TestDiff M W Ω E X Y) : GoodPair M W Ω E X Y where
  first := wx
  second := wy
  diff := h
  adj := by rw [hx.isSelfAdjoint.star_eq,hy.isSelfAdjoint.star_eq]; exact h

theorem of_small (hle : W ≤ M) (he : E ∈ W) (hx : IsStarProjection X)
    (hy : IsStarProjection Y) (wx : X ∈ W) (wy : Y ∈ W)
    (h : Cancellation.Small M Ω (X-Y)) : GoodPair M W Ω E X Y :=
  of_projection hx hy wx wy fun _ ht => (h.mul_right (hle ht)).mul_right (hle he)

end GoodPair

def paired : StarSubalgebra ℂ ((H →L[ℂ] H) × (H →L[ℂ] H)) where
  carrier := {p | GoodPair M W Ω E p.1 p.2}
  algebraMap_mem' c := GoodPair.diagonal (W.algebraMap_mem c)
  zero_mem' := GoodPair.diagonal (zero_mem W)
  one_mem' := GoodPair.diagonal (one_mem W)
  mul_mem' := fun h k => GoodPair.mul h k
  add_mem' := fun h k => GoodPair.add h k
  star_mem' := fun h => GoodPair.flip h

theorem paired_limit (hM : IsClosed (M : Set ((H →L[ℂ] H)))) (hle : W ≤ M)
    {U V E' : (H →L[ℂ] H)} (h : (U,V) ∈ (paired M W Ω E).topologicalClosure)
    (hu : U * E = U) (hv : V * E' = V) (hs : Cancellation.Small M Ω (E-E')) :
    U ∈ M ∧ V ∈ M ∧ Cancellation.Small M Ω (U-V) := by
  let L : Set ((H →L[ℂ] H) × (H →L[ℂ] H)) := {p | p.1 ∈ M ∧ p.2 ∈ M ∧ Cancellation.Small M Ω ((p.1-p.2)*E)}
  have hc : IsClosed L := (hM.preimage continuous_fst).inter
    ((hM.preimage continuous_snd).inter
      ((isClosed_small M Ω).preimage ((continuous_fst.sub continuous_snd).mul continuous_const)))
  have hb : (paired M W Ω E : Set ((H →L[ℂ] H) × (H →L[ℂ] H))) ⊆ L := by
    rintro ⟨X,Y⟩ hxy
    change GoodPair M W Ω E X Y at hxy
    refine ⟨hle hxy.first,hle hxy.second,?_⟩
    have hh := hxy.diff 1 (one_mem W)
    rwa [mul_one] at hh
  obtain ⟨hU,hV,h₁⟩ := closure_minimal hb hc h
  have he : U - V = (U-V)*E + V*(E-E') := by
    rw [sub_mul,mul_sub,hu,hv]; abel
  exact ⟨hU,hV,he.symm ▸ h₁.add (hs.mul_left V)⟩

variable {M W Ω E} {N I F I' E' F' : (H →L[ℂ] H)}

theorem exchanges (hM : IsClosed (M : Set ((H →L[ℂ] H)))) (hle : W ≤ M)
    (p : Input N I E F) (q : Input N I' E' F')
    (hi : I ∈ W) (he : E ∈ W) (hf : F ∈ W) (hn : N ∈ W)
    (hi' : I' ∈ W) (he' : E' ∈ W) (hf' : F' ∈ W)
    (hd : TestDiff M W Ω E I I') (hs : Cancellation.Small M Ω (E-E')) (ht : Cancellation.Small M Ω (F-F')) :
    ∃ U V : (H →L[ℂ] H), U ∈ M ∧ V ∈ M ∧ Cancellation.Small M Ω (U-V) ∧ star U * U = E ∧
      U * star U = F ∧ star V * V = E' ∧ V * star V = F' := by
  let S := paired M W Ω E
  have h₁ : (I,I') ∈ S := GoodPair.of_projection p.mid q.mid hi hi' hd
  have h₂ : (E,E') ∈ S := GoodPair.of_small hle he p.src q.src he he' hs
  have h₃ : (F,F') ∈ S := GoodPair.of_small hle he p.tgt q.tgt hf hf' ht
  have h₄ : (N,N) ∈ S := GoodPair.diagonal hn
  obtain ⟨U,V,hUV,a,b,c,d,e,f⟩ :=
    p.simultaneous q S.topologicalClosure S.isClosed_topologicalClosure
      (S.le_topologicalClosure h₁) (S.le_topologicalClosure h₂)
      (S.le_topologicalClosure h₃) (S.le_topologicalClosure h₄)
  obtain ⟨hU,hV,hsmall⟩ := paired_limit M W Ω E hM hle hUV c f hs
  exact ⟨U,V,hU,hV,hsmall,a,b,d,e⟩

end RieszBases.Ridge
