module

public import RieszBases.Necessity.Cutoff.TraceTests

@[expose] public section

/-!
# Projection onto the space of vanishing tests

Only the right translates by the fixed algebra need be controlled.
-/

open Filter Topology
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Cutoff.TraceSpace.Line

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {F : TraceSpace H} (B : F.Line)

def good (z : ℕ → H) : Submodule ℂ F.A where
  carrier := {x | Tendsto (fun j => B.test x (z j)) atTop (𝓝 0)}
  zero_mem' := by
    change Tendsto (fun j => B.e (star (0 : H →L[ℂ] H) (z j))) atTop (𝓝 0)
    simp
  add_mem' := by
    intro x y hx hy
    have hh := (show Tendsto (fun j => B.test x (z j)) atTop (𝓝 0) from hx).add
      (show Tendsto (fun j => B.test y (z j)) atTop (𝓝 0) from hy)
    rw [zero_add] at hh
    refine hh.congr fun j => ?_
    change B.e (star (x : H →L[ℂ] H) (z j)) +
      B.e (star (y : H →L[ℂ] H) (z j)) =
      B.e (star ((x : H →L[ℂ] H) + (y : H →L[ℂ] H)) (z j))
    rw [star_add, add_apply, map_add]
  smul_mem' := by
    intro c x hx
    have hh := (show Tendsto (fun j => B.test x (z j)) atTop (𝓝 0) from hx).const_smul
      (star c)
    rw [smul_zero] at hh
    refine hh.congr fun j => ?_
    change star c • B.e (star (x : H →L[ℂ] H) (z j)) =
      B.e (star (c • (x : H →L[ℂ] H)) (z j))
    rw [star_smul, ContinuousLinearMap.smul_apply, map_smul]

theorem fixed_pair {b : F.A} (hb : B.e (F.vec b) = F.vec b) (f : F.A) (x : H)
    (R : H →L[ℂ] H) (hR : R (F.vec f) = F.vec (f*b)) :
    ⟪F.vec b, B.test f x⟫_ℂ = ⟪F.vec f, star R x⟫_ℂ := by
  rw [test_apply, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    B.proj.isSelfAdjoint.star_eq, hb, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, hR, F.vec_mul]

private theorem fixed_norm_le {u : H} (hu : B.e u = u)
    (hd : ∀ x, B.e x = x → x ∈ closure (F.vec '' {b | B.e (F.vec b) = F.vec b}))
    (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ b : F.A, B.e (F.vec b) = F.vec b → ‖⟪F.vec b,u⟫_ℂ‖ ≤ C * ‖F.vec b‖) :
    ‖u‖ ≤ C := by
  have he : IsClosed {y : H | ‖⟪y,u⟫_ℂ‖ ≤ C * ‖y‖} :=
    isClosed_le (continuous_id.inner continuous_const).norm (continuous_const.mul continuous_norm)
  have hh : ‖⟪u,u⟫_ℂ‖ ≤ C * ‖u‖ := by
    refine he.closure_subset_iff.mpr ?_ (hd u hu)
    rintro _ ⟨b,hb,rfl⟩
    exact h b hb
  by_cases h0 : ‖u‖ = 0
  · rwa [h0]
  have hsq : ‖u‖ ^ 2 ≤ C * ‖u‖ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact (Complex.re_le_norm _).trans hh
  exact le_of_mul_le_mul_right (by simpa only [sq] using hsq)
    ((norm_nonneg u).lt_of_ne (Ne.symm h0))

theorem test_dense (z : ℕ → H) (R : F.A → H →L[ℂ] H)
    (hd : ∀ x, B.e x = x → x ∈ closure (F.vec '' {b | B.e (F.vec b) = F.vec b}))
    (hR : ∀ f b, R b (F.vec f) = F.vec (f*b))
    (hr : ∀ b, B.e (F.vec b) = F.vec b → ∀ j,
      star (R b) (z j) ∈ ((B.good z).map F.vec).topologicalClosure)
    (hb : ∀ b, B.e (F.vec b) = F.vec b → ∀ j, ‖star (R b) (z j)‖ ≤ 3 * ‖F.vec b‖)
    (f : F.A) : f ∈ B.good z := by
  let V := ((B.good z).map F.vec).topologicalClosure
  let : CompleteSpace V := ((B.good z).map F.vec).isClosed_topologicalClosure.completeSpace_coe
  let u := V.starProjection (F.vec f)
  have hu : u ∈ V := V.starProjection_apply_mem _
  change Tendsto (fun j => B.test f (z j)) atTop (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_, ⟨g, hg, rfl⟩, hdist⟩ :=
    Metric.mem_closure_iff.mp (show u ∈ closure ((B.good z).map F.vec : Set H) from hu)
      (ε/6) (by linarith)
  rw [dist_eq_norm] at hdist
  have hv : Tendsto (fun j => B.test g (z j)) atTop (𝓝 0) := hg
  filter_upwards [Metric.tendsto_nhds.mp hv (ε/2) (by linarith)] with j hj
  rw [dist_zero_right] at hj ⊢
  let y := B.test (f-g) (z j)
  have hy : B.e y = y :=
    congrArg (fun T : H →L[ℂ] H => T (star ((f-g : F.A) : H →L[ℂ] H) (z j)))
      B.proj.isIdempotentElem.eq
  have hbound : ‖y‖ ≤ ‖u - F.vec g‖ * 3 := by
    apply B.fixed_norm_le hy hd _ (by positivity)
    intro b hb'
    let r := star (R b) (z j)
    have hrv : r ∈ V := hr b hb' j
    have ho : ⟪F.vec f,r⟫_ℂ = ⟪u,r⟫_ℂ := by
      exact sub_eq_zero.mp ((inner_sub_left _ _ _).symm.trans
        (Submodule.starProjection_inner_eq_zero _ _ hrv))
    unfold y
    rw [B.fixed_pair hb' _ _ (R b) (hR _ _), map_sub, inner_sub_left]
    change ‖⟪F.vec f,r⟫_ℂ - ⟪F.vec g,r⟫_ℂ‖ ≤ _
    rw [ho, ← inner_sub_left, mul_assoc]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hb b hb' j) (norm_nonneg _))
  have he : B.test f (z j) - B.test g (z j) = y := by
    change B.e (star (f : H →L[ℂ] H) (z j)) - B.e (star (g : H →L[ℂ] H) (z j)) =
      B.e (star ((f : H →L[ℂ] H) - (g : H →L[ℂ] H)) (z j))
    rw [star_sub, sub_apply, map_sub]
  exact (norm_le_norm_sub_add _ (B.test g (z j))).trans_lt (by rw [he]; linarith)

end RieszBases.Cutoff.TraceSpace.Line
