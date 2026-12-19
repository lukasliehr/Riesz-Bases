module

public import RieszBases.Necessity.RidgeBalance
public import RieszBases.Necessity.Suspension.Columns
public import RieszBases.Necessity.Suspension.Sides

@[expose] public section

/-!
# Assembling the single-phase ridge comparison

The two displacements of the endpoints from the base phase are z and w.
The fourth displacement is z+w. The third support is enlarged by a null
set so the inclusion for cancellation holds literally.
-/

open MeasureTheory Set

noncomputable section

namespace RieszBases.Ridge

open Suspension Cancellation

local notation "E^" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- The four tail sections in translated, normalized coordinates. -/
structure Ends (n : ℕ) where
  z : E^2
  w : E^2
  F₁ : Set (E^n)
  F₂ : Set (E^n)
  F₃ : Set (E^n)
  F₄ : Set (E^n)
  m₁ : MeasurableSet F₁
  m₂ : MeasurableSet F₂
  m₃ : MeasurableSet F₃
  m₄ : MeasurableSet F₄
  c₁ : F₁ ⊆ cCube n
  c₂ : F₂ ⊆ cCube n
  c₃ : F₃ ⊆ cCube n
  c₄ : F₄ ⊆ cCube n

structure Volumes (F : Ends n) (S : Set (E^(n+1))) (u : E^(n+1)) where
  scale : ℝ
  pos : 0 < scale
  vol₁ : volume.real F.F₁ = scale * (faceArea S u).toReal
  vol₂ : volume.real F.F₂ = scale * (faceArea S (-u)).toReal
  vol₃ : volume.real F.F₃ = scale * (faceArea S (-u)).toReal
  vol₄ : volume.real F.F₄ = scale * (faceArea S u).toReal

variable (D : Data n)
local notation "Op" => (D.W →L[ℂ] D.W)

/-- Access to the corner algebra needed for the four columns. -/
structure Algebra (M : StarSubalgebra ℂ (Op)) : Prop where
  corner : Corner M D.Ω D.joint
  cut : ∀ {B}, MeasurableSet B → D.cut B ∈ M
  left : ∀ g hm hb, D.left g hm hb ∈ M

/-- Source and target equations supplied by the two polar exchanges. -/
structure Exchanges (M : StarSubalgebra ℂ (Op)) (F : Ends n) where
  Q : Op
  R : Op
  U : Op
  V : Op
  projQ : IsStarProjection Q
  projR : IsStarProjection R
  memU : U ∈ M
  memV : V ∈ M
  sourceU : star U * U = Q - D.endpoint F.z F.F₂
  sourceV : star V * V = Q - D.endpoint 0 F.F₁
  targetU : U * star U = R - D.endpoint (F.z+F.w) F.F₄
  targetV : V * star V = R - D.endpoint F.w F.F₃
  source₁ : Q * D.endpoint 0 F.F₁ = D.endpoint 0 F.F₁
  source₂ : Q * D.endpoint F.z F.F₂ = D.endpoint F.z F.F₂
  target₃ : R * D.endpoint F.w F.F₃ = D.endpoint F.w F.F₃
  target₄ : R * D.endpoint (F.z+F.w) F.F₄ = D.endpoint (F.z+F.w) F.F₄
  disjoint : D.endpoint (F.z+F.w) F.F₄ * D.endpoint F.w F.F₃ = 0
  small : Small M D.Ω (U-V)

variable {D} {M : StarSubalgebra ℂ (D.W →L[ℂ] D.W)} {F : Ends n}

theorem Algebra.column (h : Algebra D M) (z : E^2) {B : Set (E^n)}
    (hB : MeasurableSet B) : D.column z B ∈ M :=
  mul_mem (mul_mem (h.cut (measurable_tails hB))
    (h.left (D.pointPatch z).g (D.pointPatch z).meas (D.pointPatch z).bound))
    (h.cut (measurableSet_pointSet 0))

set_option maxHeartbeats 650000 in
theorem Algebra.side (h : Algebra D M) {z w w' : E^2} {B C C' : Set (E^n)}
    (hB : MeasurableSet B) (hC : MeasurableSet C) (hC' : MeasurableSet C')
    {Q R U V : D.W →L[ℂ] D.W} (hQ : IsStarProjection Q) (hR : IsStarProjection R)
    (hu : U ∈ M)
    (hb : Q * D.endpoint z B = D.endpoint z B)
    (ha : R * D.endpoint w C = D.endpoint w C)
    (ha' : R * D.endpoint w' C' = D.endpoint w' C')
    (hd : D.endpoint w' C' * D.endpoint w C = 0)
    (hs : star U * U = Q - D.endpoint z B)
    (ht : U * star U = R - D.endpoint w' C')
    (ht' : V * star V = R - D.endpoint w C) :
    Side M D.joint Q U V (D.column z B) (D.column w C) := by
  refine side_of_projections (a' := D.column w' C') hu (h.column z hB) (h.column w hC)
    (D.column_joint _ _) (D.column_joint _ _) hQ hR ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [D.column_range _ hB]; exact D.endpoint_proj _ hB
  · rw [D.column_range _ hC]; exact D.endpoint_proj _ hC
  · rw [D.column_range _ hB]; exact hb
  · rw [D.column_range _ hC]; exact ha
  · rw [D.column_range _ hC']; exact ha'
  · rw [D.column_range _ hC',D.column_range _ hC]; exact hd
  · rw [D.column_range _ hB]; exact hs
  · rw [D.column_range _ hC']; exact ht
  · rw [D.column_range _ hC]; exact ht'

private theorem zero_rev {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {X Y : H →L[ℂ] H} (hx : IsStarProjection X) (hy : IsStarProjection Y)
    (h : X * Y = 0) : Y * X = 0 := by
  have he := congrArg star h
  rwa [star_mul,hx.isSelfAdjoint.star_eq,hy.isSelfAdjoint.star_eq,star_zero] at he

theorem Exchanges.disjoint_rev (p : Exchanges D M F) :
    D.endpoint F.w F.F₃ * D.endpoint (F.z+F.w) F.F₄ = 0 := by
  exact zero_rev (D.endpoint_proj _ F.m₄) (D.endpoint_proj _ F.m₃) p.disjoint

set_option maxHeartbeats 800000 in
/-- The defect columns of B7, using only the two source and target identities. -/
def assemble {S : Set (E^(n+1))} {u : E^(n+1)} (a : Algebra D M)
    (p : Exchanges D M F) (v : Volumes F S u) : RidgeData S u where
  H := D.W
  Ω := D.Ω
  M := M
  e := D.joint
  Q := p.Q
  U := p.U
  V := p.V
  B₁ := D.column 0 F.F₁
  B₂ := D.column F.z F.F₂
  B₃ := D.column F.w F.F₃
  B₄ := D.column (F.z+F.w) F.F₄
  corner := a.corner
  proj := p.projQ
  plus := a.side F.m₂ F.m₃ F.m₄ p.projQ p.projR p.memU p.source₂ p.target₃ p.target₄
    p.disjoint p.sourceU p.targetU p.targetV
  minus := a.side F.m₁ F.m₄ F.m₃ p.projQ p.projR p.memV p.source₁ p.target₄ p.target₃
    p.disjoint_rev p.sourceV p.targetV p.targetU
  small := p.small
  Y := D.Y
  μ := D.μ
  A := (D.pointPatch F.z).set
  B := (D.pointPatch F.w).set
  D := (D.pointPatch (F.z+F.w)).set ∪ ((D.pointPatch F.z).set ∩ (D.pointPatch F.w).set)
  measurableB := (D.pointPatch F.w).measurableSet
  overlap := subset_union_right
  scale := v.scale
  pos := v.pos
  R₀ := (D.norm_column_zero_Ω F.m₁ F.c₁).trans v.vol₁
  R₁ := by
    rw [D.norm_column_Ω _ F.m₄ F.c₄, v.vol₄, D.overlap_measure]; ring
  L₀ := by rw [D.norm_column_Ω _ F.m₂ F.c₂, v.vol₂]; ring
  L₁ := by rw [D.norm_column_Ω _ F.m₃ F.c₃, v.vol₃]; ring

end RieszBases.Ridge
