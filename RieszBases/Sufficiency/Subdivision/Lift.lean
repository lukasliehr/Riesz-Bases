module

public import RieszBases.Sufficiency.Subdivision.Faces

@[expose] public section

/-!
# The lifting estimate for adapted boxes

The center of an old box can lie on a proper subface. The estimate
therefore uses any tangent chart for a face containing that center.
Clipping to a side of the parent is absorbed in the inner bound.
-/

open Filter Topology MeasureTheory Set Module
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision

open Criterion Relations

variable {d : ℕ} {P : Set (Space d)} {B : Normal P} {T : Parent B}
  {A : Finset (Plane d)} {M h : ℝ}

/-- Projection as a cylinder in the original coordinates. -/
def cylinder (I : Finset (Fin d)) (U : Tile d) : Set (Space d) :=
  {x | ∀ i ∈ I, U.lo i ≤ x i ∧ x i ≤ U.hi i}

theorem cylinder_closed (I : Finset (Fin d)) (U : Tile d) : IsClosed (cylinder I U) := by
  have he : cylinder I U = ⋂ i ∈ I, {x : Space d | U.lo i ≤ x i ∧ x i ≤ U.hi i} := by
    ext x; simp [cylinder]
  rw [he]
  exact isClosed_biInter fun i _ =>
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).inter
      (isClosed_le (PiLp.continuous_apply 2 _ i) continuous_const)

/-- Coordinate half-width on the kth scale. -/
def radius (M h : ℝ) (i : Fin d) := M ^ i.val * h

theorem radius_pos (hM : 4 ≤ M) (hh : 0 < h) (i : Fin d) : 0 < radius M h i :=
  mul_pos (pow_pos (by linarith) _) hh

theorem le_radius (hM : 4 ≤ M) (hh : 0 ≤ h) (i : Fin d) : h ≤ radius M h i :=
  le_mul_of_one_le_left hh (one_le_pow₀ (by linarith))

theorem radius_le (hM : 4 ≤ M) (hh : 0 ≤ h) (i : Fin d) : radius M h i ≤ M ^ d * h :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) i.isLt.le) hh

/-- Earlier retained coordinates, with their larger allowable factor of
two, leave at least h of slack in a dependent coordinate. -/
theorem dependent_bound (hM : 4 ≤ M) (ha : (chart A).scale ≤ M) (hh : 0 < h)
    {z : Space d} (hz : z ∈ tangent A)
    (hb : ∀ i ∈ (chart A).keep, |z i| ≤ 2 * radius M h i)
    {i : Fin d} (hi : i ∉ (chart A).keep) : |z i| + h ≤ radius M h i := by
  have hp : 1 ≤ M := by linarith
  by_cases h₀ : i.val = 0
  · have he := (chart A).earlier i hi z (by
      intro j _ hj
      have : j.val < i.val := hj
      omega)
    rw [(chart A).fix _ hz] at he
    simp [radius,h₀,he]
  let r := 2 * (M ^ (i.val-1) * h)
  have hM' : 0 < M := by linarith
  have hr : 0 ≤ r := by unfold r; positivity
  have he : |z i| ≤ M / 4 * r := by
    refine (chart A).bound_earlier ha hr z hz i hi fun j hj hji => ?_
    have hji' : j.val < i.val := hji
    exact (hb j hj).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hp (by omega : j.val ≤ i.val-1)) hh.le) (by norm_num))
  have hr' : h ≤ M ^ (i.val-1)*h := le_mul_of_one_le_left hh.le (one_le_pow₀ hp)
  have hi' : M ^ i.val = M * M ^ (i.val-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  rw [radius,hi']
  unfold r at he
  nlinarith [mul_le_mul_of_nonneg_left hr' hM'.le]

/-- Data carried by a box when processing the next face. -/
structure Placed (T : Parent B) (M : ℝ) where
  tile : Tile d
  p : Space d
  root : p ∈ T.body
  hit : ∃ n ∈ B.D, Oblique n ∧ p ∈ wall P n
  h : ℝ
  pos : 0 < h
  sub : tile.carrier ⊆ T.carrier
  inner : ∀ y ∈ T.carrier, ∀ i, |y i - p i| ≤ radius M h i →
    tile.lo i ≤ y i ∧ y i ≤ tile.hi i
  outer : ∀ y ∈ tile.carrier, ∀ i, |y i - p i| ≤ 2 * radius M h i
  strict : ∀ y ∈ tile.carrier, ∀ c ∈ T.planes, c ∉ active T.planes p → ⟪c.1,y⟫ < c.2

namespace Placed

variable (U : Placed T M)

theorem mem (hM : 4 ≤ M) : U.p ∈ U.tile.carrier :=
  fun i => U.inner U.p U.root.2 i (by simpa using (radius_pos hM U.pos i).le)

theorem hits (hM : 4 ≤ M) : U.tile.Hits B := by
  obtain ⟨n,hn,ho,hw⟩ := U.hit
  exact ⟨n,hn,ho,U.p,U.mem hM,hw⟩

theorem root_face (hx : (U.tile.carrier ∩ T.face A).Nonempty) : U.p ∈ T.face A := by
  obtain ⟨x,hx,hf⟩ := hx
  refine ⟨U.root, fun c hc => ?_⟩
  have ha := mem_active.mp (hf.2 hc)
  exact by_contra fun hn => (U.strict x hx c ha.1 hn).ne ha.2

theorem lifts (hM : 4 ≤ M) (ha : (chart A).scale ≤ M) (hp : U.p ∈ T.face A)
    {x y : Space d} (hx : x ∈ T.face A) (hy : y ∈ T.carrier)
    (he : ∀ i ∈ (chart A).keep, x i = y i)
    (hb : y ∈ cylinder (chart A).keep U.tile) (hn : Near U.h x y) :
    y ∈ U.tile.carrier := by
  have ho : ∀ i ∈ (chart A).keep, |(x-U.p) i| ≤ 2 * radius M U.h i := by
    intro i hi
    let z : Space d := WithLp.toLp 2 fun j => if j = i then y i else U.p j
    have hz : z ∈ U.tile.carrier := by
      intro j
      by_cases h : j = i
      · subst j; simpa [z] using hb i hi
      simpa [z,h] using U.mem hM j
    simpa [z,he _ hi] using U.outer z hz i
  intro i
  by_cases hi : i ∈ (chart A).keep
  · exact hb _ hi
  refine U.inner y hy i ?_
  have h := dependent_bound hM ha U.pos (sub_mem_tangent hx.2 hp.2) ho hi
  rw [PiLp.sub_apply] at h
  exact (abs_sub_le (y i) (x i) (U.p i)).trans
    (by linarith [hn.symm i])

theorem contains_near (hM : 4 ≤ M) {y : Space d} (hy : y ∈ T.carrier)
    (h : Near U.h y U.p) : y ∈ U.tile.carrier :=
  fun i => U.inner y hy i ((h i).trans (le_radius hM U.pos.le i))

theorem inside (hM : 4 ≤ M) : (interior (P ∩ U.tile.carrier)).Nonempty := by
  have hc : IsConvexBody T.body := ⟨T.compact,T.convex,T.inside⟩
  have hm : U.p ∈ closure (interior T.body) := hc.closure_interior.symm ▸ U.root
  obtain ⟨z,hz,hd⟩ := Metric.mem_closure_iff.mp hm U.h U.pos
  refine ⟨z,mem_interior_iff_mem_nhds.mpr ?_⟩
  have hd' : ∀ᶠ y in 𝓝 z, dist y U.p < U.h :=
    (continuous_id.dist continuous_const).continuousAt.eventually_lt continuousAt_const
      (by rwa [dist_comm])
  filter_upwards [mem_interior_iff_mem_nhds.mp hz,hd'] with y hy h
  exact ⟨hy.1,U.contains_near hM hy.2 (near_of_dist_le h.le)⟩

end Placed

end RieszBases.Construction.Subdivision
