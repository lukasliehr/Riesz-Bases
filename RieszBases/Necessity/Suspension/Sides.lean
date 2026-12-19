module

public import RieszBases.Toolkit.ExchangeDefects

@[expose] public section

/-!
# From source and target projections to the two side identities

This step uses only the algebra of the four endpoint projections. In
particular, no trace assumption on the full algebra is needed.
-/

open scoped InnerProductSpace

namespace RieszBases.Suspension

open Cancellation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

private theorem fixes_of_range {X Y : Op} (h : X * (Y * star Y) = Y * star Y) :
    X * Y = Y := by
  have he : (X * Y - Y) * star Y = 0 := by rw [sub_mul,mul_assoc,h,sub_self]
  apply sub_eq_zero.mp
  apply mul_star_self_eq_zero.mp
  rw [star_sub,star_mul,mul_sub,← mul_assoc,he,zero_mul,sub_self]

private theorem kills_of_range {X Y : Op} (h : X * (Y * star Y) = 0) : X * Y = 0 := by
  apply mul_star_self_eq_zero.mp
  rw [star_mul,← mul_assoc,mul_assoc X Y (star Y),h,zero_mul]

private theorem kills_of_square {X Y : Op} (h : star X * X * Y = 0) : X * Y = 0 := by
  apply star_mul_self_eq_zero.mp
  rw [star_mul, mul_assoc (star Y),← mul_assoc (star X),h,mul_zero]

/-- An orientation of the source and target identities. Here `Q` is the
union of the two source projections and `R` the union of the targets.
The column `b` corresponds to the source point omitted by `U`. The column
`a` corresponds to the target point present only for `U`. -/
theorem side_of_projections {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    {e Q R U V b a a' : Op}
    (hu : U ∈ M) (hb : b ∈ M) (ha : a ∈ M)
    (hbe : b * e = b) (hae : a * e = a)
    (hQ : IsStarProjection Q) (hR : IsStarProjection R)
    (hbp : IsStarProjection (b * star b)) (hap : IsStarProjection (a * star a))
    (hqb : Q * (b * star b) = b * star b)
    (hra : R * (a * star a) = a * star a)
    (hra' : R * (a' * star a') = a' * star a')
    (haa : (a' * star a') * (a * star a) = 0)
    (hs : star U * U = Q - b * star b)
    (ht : U * star U = R - a' * star a')
    (ht' : V * star V = R - a * star a) :
    Side M e Q U V b a := by
  have hQb := fixes_of_range hqb
  have hRa := fixes_of_range hra
  have hbb := fixes_of_range hbp.isIdempotentElem.eq
  have haa' := fixes_of_range hap.isIdempotentElem.eq
  have hUa := kills_of_range haa
  have hU : R * U = U :=
    fixes_of_range (by rw [ht,mul_sub,hR.isIdempotentElem.eq,hra'])
  refine ⟨hu,hb,ha,hbe,hae,?_,hs,?_,?_,?_,?_,hQb⟩
  · have h : Q * star U = star U := fixes_of_range (by
      rw [star_star,hs,mul_sub,hQ.isIdempotentElem.eq,hqb])
    have he := congrArg star h
    rwa [star_mul,star_star,hQ.isSelfAdjoint.star_eq] at he
  · rw [ht',sub_mul,hU]
  · rw [ht,sub_mul,hRa,hUa,sub_zero]
  · exact kills_of_square (by rw [star_star,ht',sub_mul,hRa,haa',sub_self])
  · exact kills_of_square (by rw [hs,sub_mul,hQb,hbb,sub_self])

end RieszBases.Suspension
