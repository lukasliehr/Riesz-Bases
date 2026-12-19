module

public import RieszBases.Necessity.Ridge.Polar

@[expose] public section

/-!
# Simultaneous polar exchanges

Each sign has a middle, a source and a target projection. A norm-closed
star algebra of pairs which contains all the input pairs also contains the
pair of normalized exchanges.
-/

open Filter Topology
open scoped CStarAlgebra

noncomputable section

namespace RieszBases.Ridge

section Prod

variable {A : Type*} [CStarAlgebra A]

private theorem pair_proj {a b : A} (ha : IsStarProjection a) (hb : IsStarProjection b) :
    IsStarProjection (a,b) where
  isIdempotentElem := Prod.ext ha.isIdempotentElem.eq hb.isIdempotentElem.eq
  isSelfAdjoint := Prod.ext ha.isSelfAdjoint.star_eq hb.isSelfAdjoint.star_eq

theorem Raw.pair {I E F M J B I' E' F' M' J' B' : A}
    (p : Raw I E F M J B) (q : Raw I' E' F' M' J' B') :
    Raw (I,I') (E,E') (F,F') (M,M') (J,J') (B,B') where
  projI := pair_proj p.projI q.projI
  projE := pair_proj p.projE q.projE
  projF := pair_proj p.projF q.projF
  projM := pair_proj p.projM q.projM
  supp := Prod.ext p.supp q.supp
  comm := Prod.ext p.comm q.comm
  source := Prod.ext p.source q.source
  target := Prod.ext p.target q.target
  inv₁ := Prod.ext p.inv₁ q.inv₁
  inv₂ := Prod.ext p.inv₂ q.inv₂
  formula := by
    obtain ⟨T,ht,ht',he⟩ := p.formula
    obtain ⟨U,hu,hu',hf⟩ := q.formula
    exact ⟨(T,U),Prod.ext ht hu,Prod.ext ht' hu',Prod.ext he hf⟩

end Prod

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)

structure Input (M I E F : Op) : Prop where
  occ : IsStarProjection M
  mid : IsStarProjection I
  src : IsStarProjection E
  tgt : IsStarProjection F
  hIE : I * E = 0
  hIF : I * F = 0
  gapE : ‖I + E - M‖ < 1
  gapF : ‖I + F - M‖ < 1

set_option Elab.async false

variable {M I E F I' E' F' : H →L[ℂ] H}

theorem Input.exists_raw (h : Input M I E F) : ∃ J B : H →L[ℂ] H, Raw I E F M J B := by
  obtain ⟨J,B,hj,_,hc,hs,ht,⟨h₁,h₂,h₃⟩,_⟩ :=
    exchange_explicit h.mid h.src h.tgt h.occ h.hIE h.hIF
      (max_lt h.gapE h.gapF) (le_max_left _ _) (le_max_right _ _)
  exact ⟨J,B,h.mid,h.src,h.tgt,h.occ,hj,hc,hs,ht,h₁,h₂,h₃⟩

theorem Input.simultaneous (p : Input M I E F) (q : Input M I' E' F')
    (S : StarSubalgebra ℂ (Op × Op)) (hS : IsClosed (S : Set (Op × Op)))
    (hi : (I,I') ∈ S) (he : (E,E') ∈ S) (hf : (F,F') ∈ S) (hm : (M,M) ∈ S) :
    ∃ U V : Op, (U,V) ∈ S ∧ star U * U = E ∧ U * star U = F ∧ U * E = U ∧
      star V * V = E' ∧ V * star V = F' ∧ V * E' = V := by
  obtain ⟨J,B,h⟩ := p.exists_raw
  obtain ⟨J',B',h'⟩ := q.exists_raw
  let W := (J,J') * CFC.sqrt (B,B')
  have hp := h.pair h'
  have hw : W ∈ S := hp.polar_mem S hS hi he hf hm
  have hs : star W * W = (E,E') := hp.polar_source
  have ht : W * star W = (F,F') := hp.polar_target
  have hu : W * (E,E') = W := by
    have h₀ : (F,F') * W * (E,E') = W := hp.polar_supp
    calc
      _ = (F,F') * W * (E,E') * (E,E') := congrArg (· * (E,E')) h₀.symm
      _ = W := by rw [mul_assoc, hp.projE.isIdempotentElem.eq, h₀]
  exact ⟨W.1,W.2,hw,congrArg Prod.fst hs,congrArg Prod.fst ht,congrArg Prod.fst hu,
    congrArg Prod.snd hs,congrArg Prod.snd ht,congrArg Prod.snd hu⟩

end RieszBases.Ridge
