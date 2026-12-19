module

public import RieszBases.Necessity.TorusTransfer
public import RieszBases.Necessity.Cones
public import RieszBases.Toolkit.Normalization

@[expose] public section

/-!
# Proposition 7.1 for the lattice, and Proposition 8.1

`stationaryData_of_normalized`: if a convex body `K ⊆ (-1/8, 1/8)^d` has a Riesz basis of
exponentials with integer frequencies, then the data `StationaryData (interior K)` exist. They are
built on `L²` of the hull of the frequency set (with a shift-invariant probability measure), with
the spectral projections of the shift action of `ℤ^d`, the constant function `1`, and the constant
stationary projection `M = 𝟙_{0 ∈ ω}`; the comparison estimate is the fiber estimate
`hull_fiber`, transported from the torus to the cube `(-1/4, 1/4)^d`.

`isClosed_radialCone_of_admits` (Proposition 8.1): by the normalization lemma every convex body
admitting a Riesz basis of exponentials is a scaled copy of such a `K`, and radial cones are
invariant under scaling.
-/

open MeasureTheory Set Filter Topology
open scoped Pointwise

namespace RieszBases

local notation "E^" d => EuclideanSpace ℝ (Fin d)

/-- **Proposition 7.1** (for the lattice `ℤ^d`, in the form used in Section 8). -/
theorem stationaryData_of_normalized {d : ℕ} {K Λ₀ : Set (E^d)} (hKc : IsCompact K)
    (hKcv : Convex ℝ K) (hsmall : ∀ x ∈ K, ∀ i, |x i| < 1 / 8)
    (h : IsRieszBasisOfExponentials K Λ₀) (hZ : ∀ ξ ∈ Λ₀, ∀ j, ∃ n : ℤ, ξ j = n) :
    Nonempty (StationaryData (interior K)) := by
  set Ω := interior K with hΩ
  have hΩK : Ω ⊆ K := interior_subset
  have hΩsmall : ∀ x ∈ Ω, ∀ i, |x i| < 1 / 4 := fun x hx i =>
    (hsmall x (hΩK hx) i).trans (by norm_num)
  have hΩcube : Ω ⊆ cCube d := fun x hx i => by
    have := hsmall x (hΩK hx) i
    rw [abs_lt] at this
    exact ⟨by linarith, by linarith⟩
  have hΩm : MeasurableSet Ω := isOpen_interior.measurableSet
  -- the Riesz basis for `Ω`
  have hrestrict : volume.restrict K = volume.restrict Ω :=
    Measure.restrict_congr_set
      (interior_ae_eq_of_null_frontier (Convex.addHaar_frontier volume hKcv)).symm
  have hΩrb : IsRieszBasisOfExponentials Ω Λ₀ := by
    rw [isRieszBasisOfExponentials_iff] at h ⊢
    rwa [← hrestrict]
  -- on the torus
  set Kt := tLift d ⁻¹' Ω with hKt
  have hmeas : ∀ {S : Set (E^d)}, MeasurableSet S → MeasurableSet (tLift d ⁻¹' S) :=
    fun hS => measurableEmbedding_tLift.measurable hS
  have hKtm : MeasurableSet Kt := hmeas hΩm
  have hT := isRieszFamily_torus_of_isRieszBasis hΩcube hΩm hΩrb hZ
  obtain ⟨γ, hγ0, hγ1, hFB⟩ := exists_formBound_of_isRieszFamily hKtm hT
  obtain ⟨ν, hνp, hν⟩ := exists_hullMeasure (fourierCoeffSet Kt) γ ⟨_, hFB⟩
  have := hνp
  set R := koopman ν hν with hR
  have hfib := ae_tProj_of_ae (hull_fiber hKtm hγ0 ν hν)
  -- the open set `U`
  set U : Set (E^d) := {z | ∀ i, |z i| < 1 / 4} with hU
  have hUo : IsOpen U := by
    have : U = ⋂ i, {z : E^d | |z i| < 1 / 4} := by
      ext z
      simp [hU]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  have hKU : closure Ω ⊆ U := by
    refine (closure_minimal hΩK hKc.isClosed).trans fun x hx i => ?_
    exact (hsmall x hx i).trans (by norm_num)
  have h0 : ∀ S : Set (E^d), ((0 : UnitAddTorus (Fin d)) ∈ tLift d ⁻¹' S ↔ (0 : E^d) ∈ S) := by
    intro S
    rw [mem_preimage, tLift_zero]
  classical
  exact ⟨{
    H := Lp ℂ 2 ν
    proj := fun S => R.spec (tLift d ⁻¹' S)
    isStarProjection_proj := fun S hS => R.isStarProjection_spec (hmeas hS)
    proj_mul_proj := fun S T hS hT hST =>
      R.spec_mul_spec_of_subset (hmeas hS) (hmeas hT) (preimage_mono hST)
    tendsto_proj := fun S T hS hT hlim y =>
      R.tendsto_spec (fun n => hmeas (hS n)) (hmeas hT) (fun θ => hlim (tLift d θ)) y
    one := oneLp ν
    one_ne_zero := oneLp_ne_zero ν
    proj_one_of_mem := fun S hS hS0 => by
      rw [R.spec_of_invariant (koopman_oneLp ν hν) (hmeas hS), ite_eq_left ((h0 S).2 hS0)]
    proj_one_of_notMem := fun S hS hS0 => by
      rw [R.spec_of_invariant (koopman_oneLp ν hν) (hmeas hS),
        ite_eq_right (fun h' => hS0 ((h0 S).1 h'))]
    M := fun _ => hullProj ν
    continuous_M := continuous_const
    isStarProjection_M := fun _ => isStarProjection_hullProj ν
    γ := γ
    γ_lt_one := hγ1
    U := U
    isOpen_U := hUo
    closure_subset_U := hKU
    norm_sub_le := by
      filter_upwards [hfib] with z hz hzU
      have hzc : z ∈ cCube d := fun i => by
        have := hzU i
        rw [abs_lt] at this
        exact ⟨by linarith, by linarith⟩
      have hset : tLift d ⁻¹' {ξ | z + ξ ∈ Ω} = {θ | tProj z + θ ∈ Kt} :=
        setOf_add_tLift_mem_eq hΩsmall hzU
      change ‖R.spec (tLift d ⁻¹' {ξ | z + ξ ∈ Ω}) - hullProj ν‖ ≤ γ
      rw [hset]
      exact hz hzc }⟩

/-- Radial cones are invariant under scaling. -/
theorem radialCone_smul_image {d : ℕ} (K : Set (E^d)) {r : ℝ} (hr : 0 < r) (x : E^d) :
    radialCone ((fun y => r • y) '' K) (r • x) = radialCone K x := by
  ext v
  constructor
  · rintro ⟨t, ht, y, hy, hyeq⟩
    refine ⟨t / r, div_pos ht hr, ?_⟩
    have hyeq' : r • y = r • x + t • v := hyeq
    have : x + (t / r) • v = y := by
      calc x + (t / r) • v = r⁻¹ • (r • x + t • v) := by
            rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, div_eq_inv_mul]
        _ = r⁻¹ • (r • y) := by rw [hyeq']
        _ = y := by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    rw [this]
    exact hy
  · rintro ⟨t, ht, hmem⟩
    refine ⟨r * t, mul_pos hr ht, x + t • v, hmem, ?_⟩
    show r • (x + t • v) = r • x + (r * t) • v
    rw [smul_add, smul_smul]

/-- **Proposition 8.1** (paper, Section 8). If a convex body admits a Riesz basis of exponentials,
then all its radial cones are closed. -/
theorem isClosed_radialCone_of_admits {d : ℕ} {K : Set (E^d)} (hKc : IsCompact K)
    (hKcv : Convex ℝ K) (hint : (interior K).Nonempty) (h : AdmitsRieszBasisOfExponentials K) :
    ∀ x ∈ K, IsClosed (radialCone K x) := by
  obtain ⟨r, Λ, hr, hZ, hsmall, hrb⟩ :=
    exists_lattice_normalization hKc h (ρ := 1 / 8) (by norm_num)
  set K' := (fun x => r • x) '' K with hK'
  have hK'eq : K' = r • K := Set.image_smul
  have hK'c : IsCompact K' := hKc.image (continuous_const_smul r)
  have hK'cv : Convex ℝ K' := by rw [hK'eq]; exact hKcv.smul r
  have hK'int : (interior K').Nonempty := by
    rw [hK'eq, interior_smul₀ hr.ne']
    exact hint.smul_set
  have hK'small : ∀ y ∈ K', ∀ i, |y i| < 1 / 8 := by
    rintro _ ⟨x, hx, rfl⟩ i
    exact hsmall x hx i
  obtain ⟨D⟩ := stationaryData_of_normalized hK'c hK'cv hK'small hrb hZ
  have hcl := isClosed_radialCone_of_stationaryData hK'c hK'cv hK'int D
  intro x hx
  rw [← radialCone_smul_image K hr x]
  exact hcl _ ⟨x, hx, rfl⟩

end RieszBases
