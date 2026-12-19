module

public import RieszBases.Toolkit.Cancellation
public import RieszBases.Toolkit.Exchange

@[expose] public section

/-!
# From a pair of boundary exchanges to the finite trace identity

In Lemma 11.2 take U = W₁, V = W₂. The column b has final projection A₂,
and a has final projection A₁'. The second exchange interchanges 1 and 2.
All traces are taken in the invariant corner.
-/

open Filter Topology
open scoped InnerProductSpace

namespace RieszBases.Cancellation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)

structure Corner (M : StarSubalgebra ℂ (Op)) (Ω : H) (e : Op) : Prop where
  proj : IsStarProjection e
  trace : ∀ X ∈ M, ‖e (X Ω)‖ = ‖e (star X Ω)‖

/-- Only one orientation of smallness is needed for U-V. -/
def Small (M : StarSubalgebra ℂ (Op)) (Ω : H) (X : Op) : Prop :=
  ∀ S : ℕ → Op, (∀ n, S n ∈ M) → RowBound S →
    Tendsto (fun n => X (S n Ω)) atTop (𝓝 0)

/-- Source, target and corner identities for one of the two exchanges. -/
structure Side (M : StarSubalgebra ℂ (Op)) (e Q U V b a : Op) : Prop where
  memU : U ∈ M
  memb : b ∈ M
  mema : a ∈ M
  be : b * e = b
  ae : a * e = a
  UQ : U * Q = U
  source : star U * U = Q - b * star b
  target : V * star V * U = U - a * star a * U
  range_a : U * star U * a = a
  kill_a : star V * a = 0
  kill_b : U * b = 0
  Qb : Q * b = b

variable {M : StarSubalgebra ℂ (H →L[ℂ] H)} {Ω : H}
  {e Q U V b a b' a' : H →L[ℂ] H}

theorem RowBound.vanish {S : ℕ → Op} (h : RowBound S) (x : H) :
    Tendsto (fun k => star (S k) x) atTop (𝓝 0) := by
  have hs : Summable (fun k => ‖star (S k) x‖ ^ 2) := by
    refine summable_of_sum_le (c := ‖x‖ ^ 2) (fun _ => sq_nonneg _) fun s => ?_
    obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
    exact (Finset.sum_le_sum_of_subset_of_nonneg hN (fun _ _ _ => sq_nonneg _)).trans (h x N)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa using hs.tendsto_atTop_zero.sqrt

/-- A column supported on the invariant corner gives a small projection. -/
theorem Corner.small_column (h : Corner M Ω e) (hb : b ∈ M) (he : b * e = b) :
    Small M Ω (b * star b) := by
  intro S hm hs
  have h0 : e * star b = star b := by
    have := congrArg star he
    rwa [star_mul, h.proj.isSelfAdjoint.star_eq] at this
  have h1 : Tendsto (fun k => e (star (S k) (b Ω))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (e.continuous.tendsto 0).comp (hs.vanish (b Ω))
  have h2 : Tendsto (fun k => star b (S k Ω)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero] at h1 ⊢
    refine h1.congr fun k => ?_
    have ht := h.trace (star b * S k) (mul_mem (star_mem hb) (hm k))
    rw [star_mul, star_star, mul_apply_eq_comp, mul_apply_eq_comp, ← mul_apply_eq_comp e,
      h0] at ht
    exact ht.symm
  simpa [Function.comp_def, mul_apply_eq_comp] using (b.continuous.tendsto 0).comp h2

noncomputable def cross (Q U V : Op) : Op := star V * U + (1 - Q)

noncomputable def cols (U b a : Op) : Bool → Op
  | false => b
  | true => star U * a

theorem cross_star (hQ : IsStarProjection Q) : star (cross Q U V) = cross Q V U := by
  simp [cross, star_mul, hQ.isSelfAdjoint.star_eq]

theorem Side.loss_id (s : Side M e Q U V b a) (r : Side M e Q V U b' a')
    (hQ : IsStarProjection Q) :
    star (cross Q U V) * cross Q U V =
      1 - b * star b - (star U * a) * star (star U * a) := by
  have h1 : Q * star V = star V := by
    have := congrArg star r.UQ
    rwa [star_mul, hQ.isSelfAdjoint.star_eq] at this
  have hz : (1 - Q) * (star V * U) = 0 := by
    rw [← mul_assoc, sub_mul, one_mul, h1, sub_self, zero_mul]
  have hz' : star U * V * (1 - Q) = 0 := by
    rw [mul_assoc, mul_sub, mul_one, r.UQ, sub_self, mul_zero]
  rw [cross_star hQ, cross, cross, add_mul, mul_add, mul_add, hz, hz', add_zero, zero_add,
    hQ.one_sub.isIdempotentElem.eq, star_mul, star_star]
  calc
    _ = star U * (V * star V * U) + (1 - Q) := by simp only [mul_assoc]
    _ = _ := by rw [s.target, mul_sub, s.source]; noncomm_ring

theorem Side.loss (s : Side M e Q U V b a) (r : Side M e Q V U b' a')
    (hQ : IsStarProjection Q) : Loss (cross Q U V) (cols U b a) := by
  intro y
  let T := cross Q U V
  let l := star U * a
  have hi : star T * T + b * star b + l * star l = 1 := by
    rw [show star T * T = 1 - b * star b - l * star l from s.loss_id r hQ]
    abel
  have hnorm (X : Op) : (⟪y, (star X * X) y⟫_ℂ).re = ‖X y‖ ^ 2 := by
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  have h := congrArg (fun X : Op => (⟪y, X y⟫_ℂ).re) hi
  have hb := hnorm (star b)
  have hl := hnorm (star l)
  rw [star_star] at hb hl
  simp only [add_apply, inner_add_right, Complex.add_re, hnorm T, hb, hl] at h
  have hy : (⟪y, (1 : Op) y⟫_ℂ).re = ‖y‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) y).symm
  rw [hy] at h
  rw [Fintype.sum_bool]
  change ‖y‖ ^ 2 = ‖T y‖ ^ 2 + (‖star l y‖ ^ 2 + ‖star b y‖ ^ 2)
  linarith

theorem Side.kill (s : Side M e Q U V b a) (hQ : IsStarProjection Q) (i : Bool) :
    cross Q U V * cols U b a i = 0 := by
  have h1 : Q * star U = star U := by
    have := congrArg star s.UQ
    rwa [star_mul, hQ.isSelfAdjoint.star_eq] at this
  cases i
  · rw [cols, cross, add_mul, mul_assoc, s.kill_b, mul_zero, sub_mul, one_mul, s.Qb, sub_self,
      add_zero]
  · rw [cols, cross, add_mul, mul_assoc, ← mul_assoc U, s.range_a, s.kill_a, zero_add,
      ← mul_assoc, sub_mul, one_mul, h1, sub_self, zero_mul]

theorem Side.norm_transfer (s : Side M e Q U V b a) (x : H) :
    ‖star U (a x)‖ ^ 2 = ‖a x‖ ^ 2 := by
  have he : U (star U (a x)) = a x := by rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, s.range_a]
  have hh : ⟪star U (a x), star U (a x)⟫_ℂ = ⟪a x,a x⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint] at he ⊢
    rw [ContinuousLinearMap.adjoint_inner_left, he]
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hh]


theorem Side.col_e (s : Side M e Q U V b a) (i : Bool) : cols U b a i * e = cols U b a i := by
  cases i
  · exact s.be
  · rw [cols, mul_assoc, s.ae]

theorem Side.col_mem (s : Side M e Q U V b a) (i : Bool) : cols U b a i ∈ M := by
  cases i
  · exact s.memb
  · exact mul_mem (star_mem s.memU) s.mema

theorem Side.cross_mem (s : Side M e Q U V b a) (r : Side M e Q V U b' a') :
    cross Q U V ∈ M := by
  have hQ : Q ∈ M := by
    rw [← sub_add_cancel Q (b * star b), ← s.source]
    exact add_mem (mul_mem (star_mem s.memU) s.memU) (mul_mem s.memb (star_mem s.memb))
  exact add_mem (mul_mem (star_mem r.memU) s.memU) (sub_mem (one_mem M) hQ)

theorem Side.rowNull (r : Side M e Q V U b' a')
    (h : Corner M Ω e) (hΔ : Small M Ω (U - V)) :
    RowNull (M : Set (Op)) (cross Q U V) Ω := by
  intro S hm hs
  have he : cross Q U V - 1 = star V * (U - V) - b' * star b' := by
    rw [cross, mul_sub, r.source]
    abel
  have h₁ := ((star V).continuous.tendsto 0).comp (hΔ S hm hs)
  rw [map_zero] at h₁
  have h₂ := h.small_column r.memb r.be S hm hs
  have ht := h₁.sub h₂
  rw [sub_zero] at ht
  refine ht.congr fun k => ?_
  change (star V * (U - V) - b' * star b') (S k Ω) = _
  rw [← he]
  rfl

theorem Corner.balance (h : Corner M Ω e) (s : Side M e Q U V b a)
    (r : Side M e Q V U b' a') (hQ : IsStarProjection Q) (hΔ : Small M Ω (U - V)) :
    ‖a' Ω‖ ^ 2 + ‖b' Ω‖ ^ 2 = ‖a Ω‖ ^ 2 + ‖b Ω‖ ^ 2 := by
  have hΔ' : Small M Ω (V - U) := by
    intro S hm hs
    rw [← neg_sub U V]
    simpa [neg_apply] using (hΔ S hm hs).neg
  have hstar : star (cross Q U V) = cross Q V U := cross_star hQ
  let T := cross Q U V
  let L := cols U b a
  let R := cols V b' a'
  have ht : T ∈ M := s.cross_mem r
  have htr : ∀ (k : ℕ) i j, ‖star (L i) ((T ^ k) (R j Ω))‖ =
      ‖star (R j) ((star T ^ k) (L i Ω))‖ := by
    intro k i j
    have hm : star (L i) * T ^ k * R j ∈ M :=
      mul_mem (mul_mem (star_mem (s.col_mem i)) (pow_mem ht k)) (r.col_mem j)
    have hl : e * star (L i) = star (L i) := by
      have := congrArg star (s.col_e i)
      rwa [star_mul, h.proj.isSelfAdjoint.star_eq] at this
    have hr : e * star (R j) = star (R j) := by
      have := congrArg star (r.col_e j)
      rwa [star_mul, h.proj.isSelfAdjoint.star_eq] at this
    have hv := h.trace _ hm
    simp only [star_mul, star_star, star_pow, mul_apply_eq_comp] at hv
    rw [← mul_apply_eq_comp e, hl, ← mul_apply_eq_comp e, hr] at hv
    exact hv
  have hL : Loss T L := s.loss r hQ
  have hR : Loss (star T) R := by rw [show star T = cross Q V U from hstar]; exact r.loss s hQ
  have hres := defect_balance hL hR Ω
    (fun j => by rw [← mul_apply_eq_comp, show star T = cross Q V U from hstar,
      show cross Q V U * R j = 0 from r.kill hQ j]; rfl)
    (fun i => by rw [← mul_apply_eq_comp, show T * L i = 0 from s.kill hQ i]; rfl)
    (M := (M : Set (Op))) (fun k j => mul_mem (pow_mem ht k) (r.col_mem j))
    (fun k i => mul_mem (pow_mem (star_mem ht) k) (s.col_mem i))
    (r.rowNull h hΔ) (by rw [show star T = cross Q V U from hstar]; exact s.rowNull h hΔ') htr
  simpa only [Fintype.sum_bool, L, R, cols, mul_apply_eq_comp, s.norm_transfer, r.norm_transfer]
    using hres

end RieszBases.Cancellation
