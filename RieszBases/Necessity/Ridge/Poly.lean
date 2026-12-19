module

public import RieszBases.Geometry.Minkowski
public import RieszBases.Necessity.Ridge.Region

@[expose] public section

/-!
# A finite list of inequalities for a translated small polytope

The origin in the real coordinates will be the first endpoint of the lower
face. Translation in the tail variables is fixed by the Fubini argument.
-/

open Filter Topology Set MeasureTheory Metric
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Ridge

open Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)

variable {d n : ℕ}

theorem finite_halfspaces {K : Set (E^d)} (hp : IsPolytope K) (hi : (interior K).Nonempty) :
    ∃ (A : Finset (E^d)) (b : (E^d) → ℝ), (∀ v ∈ A, ‖v‖ = 1) ∧
      ∀ x, x ∈ K ↔ ∀ v ∈ A, ⟪v,x⟫ ≤ b v := by
  classical
  obtain ⟨V,rfl⟩ := hp
  obtain ⟨p,hp⟩ := hi
  obtain ⟨r, hr, hballp⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  let f := fun x => x-p
  let W := V.image f
  let P := convexHull ℝ (W : Set (E^d))
  have he : P = f '' convexHull ℝ (V : Set (E^d)) := by
    unfold P W
    rw [Finset.coe_image]
    have h := (AffineEquiv.constVAdd ℝ (E^d) (-p)).toAffineMap.image_convexHull (V : Set (E^d))
    have h' : ((AffineEquiv.constVAdd ℝ (E^d) (-p)).toAffineMap : (E^d) → E^d) = f := by
      funext x; simp [f,sub_eq_neg_add]
    rw [h'] at h
    exact h.symm
  have hb : ball (0 : E^d) r ⊆ P := by
    rw [he]
    intro x hx
    refine ⟨x+p,interior_subset (hballp ?_), by simp [f]⟩
    rwa [mem_ball,dist_eq_norm,add_sub_cancel_right,← dist_zero_right]
  obtain ⟨A,hA,_,hrep⟩ := exists_hrep_unit hr hb
  refine ⟨A,fun v => suppFun P v + ⟪v,p⟫,hA,fun x => ?_⟩
  have h : x ∈ convexHull ℝ (V : Set (E^d)) ↔ x-p ∈ P := by
    rw [he]
    exact ⟨fun hx => ⟨x,hx,rfl⟩,fun ⟨y,hy,hxy⟩ => (show y = x from sub_left_inj.mp hxy) ▸ hy⟩
  have hrep' : P = {y | ∀ v ∈ A, ⟪v,y⟫ ≤ suppFun P v} := hrep
  rw [h]
  conv_lhs => rw [hrep']
  simp only [mem_ofPred,inner_sub_right,sub_le_iff_le_add]

/-- A compact region presented by finitely many unit normals. -/
structure Poly (n : ℕ) where
  K : Set (E^(n+2))
  compact : IsCompact K
  small : ∀ x ∈ K, ∀ i, |x i| < 1 / 4
  normals : Finset (E^(n+2))
  b : (E^(n+2)) → ℝ
  unit : ∀ v ∈ normals, ‖v‖ = 1
  mem : ∀ x, x ∈ K ↔ ∀ v ∈ normals, ⟪v,x⟫ ≤ b v

namespace Poly

theorem translated {K : Set (E^(n+2))} (hp : IsPolytope K) (hi : (interior K).Nonempty)
    (hs : ∀ x ∈ K, ∀ i, |x i| < 1 / 32) {o : E^(n+2)} (ho : ∀ i, |o i| < 1 / 8) :
    ∃ P : Poly n, P.K = {x | o+x ∈ K} := by
  obtain ⟨A,b,hA,hrep⟩ := finite_halfspaces hp hi
  let L := {x | o+x ∈ K}
  have hc : IsCompact L := by
    have he : L = (fun x => x-o) '' K := by
      ext x
      exact ⟨fun h => ⟨o+x,h,by abel_nf⟩,fun ⟨y,hy,h⟩ => by
        change o+x ∈ K
        rwa [← h,show o+(y-o) = y by abel_nf]⟩
    rw [he]
    exact hp.isCompact.image (by fun_prop)
  have hl : ∀ x ∈ L, ∀ i, |x i| < 1 / 4 := by
    intro x hx i
    have h := hs (o+x) hx i
    have h' := ho i
    simp only [PiLp.add_apply,abs_lt] at h h' ⊢
    constructor <;> linarith
  refine ⟨⟨L,hc,hl,A,fun v => b v - ⟪v,o⟫,hA,?_⟩,rfl⟩
  intro x
  change o+x ∈ K ↔ _
  rw [hrep]
  simp only [inner_add_right,le_sub_iff_add_le']

variable (P : Poly n)

theorem measurable : MeasurableSet P.K := P.compact.measurableSet

theorem isSmall : Suspension.Small P.K := fun x hx =>
  ⟨(P.small x hx 0).trans (by norm_num), (P.small x hx (Fin.succ 0)).trans (by norm_num)⟩

theorem mem_interior (x : E^(n+2)) :
    x ∈ interior P.K ↔ ∀ v ∈ P.normals, ⟪v,x⟫ < P.b v := by
  constructor
  · intro hx v hv
    have ht : Tendsto (fun s : ℝ => x+s • v) (𝓝[>] 0) (𝓝 x) := by
      simpa using! ((continuous_const.add (continuous_id.smul continuous_const) :
        Continuous fun s : ℝ => x + s • v).continuousWithinAt
          (s := Ioi 0) (x := 0)).tendsto
    obtain ⟨s,h₁,h₂⟩ := ((ht.eventually (mem_interior_iff_mem_nhds.mp hx)).and
      (eventually_mem_nhdsWithin (a := 0) (s := Ioi (0 : ℝ)))).exists
    have he := (P.mem _).mp h₁ v hv
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,P.unit v hv] at he
    have : 0 < s := h₂
    linarith
  · intro h
    rw [mem_interior_iff_mem_nhds]
    have he : ∀ᶠ y in 𝓝 x, ∀ v ∈ P.normals, ⟪v,y⟫ < P.b v := by
      rw [eventually_all_finset]
      intro v hv
      exact (continuous_const.inner continuous_id).continuousAt.eventually_lt
        continuousAt_const (h v hv)
    exact he.mono fun y hy => (P.mem y).mpr fun v hv => (hy v hv).le

end Poly

end RieszBases.Ridge
