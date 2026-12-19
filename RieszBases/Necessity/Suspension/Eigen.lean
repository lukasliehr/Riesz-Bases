module

public import RieszBases.Necessity.Suspension.Cuts

@[expose] public section

/-!
# Eigenspaces in the suspension variables

The countability needed to pass between the almost-everywhere and Hilbert
statements comes from a countable subintersection of closed spectral sets.
This imposes no countability condition on the family of translations.
-/

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

noncomputable section

namespace RieszBases.Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)
local notation "T^" n => UnitAddTorus (Fin n)

variable {n : ℕ} {ι : Type*}

def band (n : ℕ) (v : ι → E^2) (c : ι → ℂ) : Set (E^(n+2)) :=
  ⋂ i, {x | e (v i) (lead x) = c i}

theorem mem_band (v : ι → E^2) (c : ι → ℂ) (x : E^(n+2)) :
    x ∈ band n v c ↔ ∀ i, e (v i) (lead x) = c i := mem_iInter

theorem closed_band (v : ι → E^2) (c : ι → ℂ) : IsClosed (band n v c) :=
  isClosed_iInter fun i => isClosed_eq ((continuous_e (v i)).comp continuous_lead) continuous_const

theorem phase_separates {a b : ℝ} (h : ∀ t : ℝ, Cutoff.phase (t*a) = Cutoff.phase (t*b)) :
    a = b := by
  by_contra hne
  let t := (2 * (a-b))⁻¹
  have he : t*a - t*b = 1/2 := by
    have hab := sub_ne_zero.mpr hne
    unfold t
    field_simp
  have hx : Cutoff.phase (1/2) = 1 := by
    rw [← he,Cutoff.phase_sub, h t,Complex.mul_conj', Cutoff.phase_norm]
    norm_num
  exact Cutoff.phase_ne_one (by norm_num : (1:ℝ)/2 ≠ 0) (by norm_num) hx

theorem exp_smul (t : ℝ) (v z : E^2) :
    e (t • v) z = Cutoff.phase (t * ⟪v,z⟫_ℝ) := by
  rw [e_eq_exp_ofReal_mul_I, real_inner_smul_left, Cutoff.phase, mul_comm _ (2 * Real.pi)]

theorem band_line (n : ℕ) (v : E^2) (a : ℝ) :
    band n (fun t : ℝ => t • v) (fun t => Cutoff.phase (t*a)) = lineSet n v a := by
  ext x
  rw [mem_band]
  simp only [exp_smul,lineSet,mem_ofPred]
  exact ⟨phase_separates,fun h _ => by rw [h]⟩

theorem band_point (n : ℕ) (z : E^2) :
    band n id (fun v => e v z) = pointSet n z := by
  ext x
  rw [mem_band]
  change (∀ v, e v (lead x) = e v z) ↔ lead x = z
  constructor
  · intro h
    refine ext_inner_left ℝ fun v => phase_separates fun t => ?_
    rw [← exp_smul,← exp_smul,h]
  · intro h v
    rw [h]

private theorem multiplier_eq_iff {G J A : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [MeasurableSpace A] (μ : J → Measure A)
    (V : G ≃ₗᵢ[ℂ] lp (fun i => Lp ℂ 2 (μ i)) 2) (F : J → A → ℂ)
    {x y : G} (h : ∀ i, V y i =ᵐ[μ i] fun θ => F i θ * V x i θ) (c : ℂ) :
    y = c • x ↔ ∀ i, ∀ᵐ θ ∂μ i, V x i θ ≠ 0 → F i θ = c := by
  have he (i : J) : V (c • x) i =ᵐ[μ i] fun θ => c * V x i θ := by
    rw [map_smul,lp.coeFn_smul,Pi.smul_apply]
    exact Lp.coeFn_smul _ _
  constructor
  · intro h' i
    rw [h'] at h
    filter_upwards [h i,he i] with θ h₁ h₂ hn
    exact mul_right_cancel₀ hn (h₁.symm.trans h₂)
  · intro h'
    apply V.injective
    refine lp.ext (funext fun i => Lp.ext ?_)
    filter_upwards [h i,he i,h' i] with θ h₁ h₂ hs
    rw [h₁,h₂]
    by_cases h₀ : V x i θ = 0
    · rw [h₀,mul_zero,mul_zero]
    rw [hs h₀]

namespace Data

variable (D : Data n)

theorem cut_eq_iff {B : Set (E^(n+2))} (hB : MeasurableSet B) (x : D.W) :
    D.cut B x = x ↔ ∀ i : Block, ∀ᵐ θ ∂D.R.modelMeasure i.1,
      D.fourier x i θ ≠ 0 → freq i.2 θ ∈ B := by
  have he := multiplier_eq_iff (fun i : Block => D.R.modelMeasure i.1) D.fourier
    (fun i θ => (freq i.2 ⁻¹' B).indicator 1 θ) (x := x) (y := D.cut B x) (D.fourier_cut hB x) 1
  have hs : ∀ (i : Block) θ, (freq i.2 ⁻¹' B).indicator (1 : (T^(n+2)) → ℂ) θ = 1 ↔
      freq i.2 θ ∈ B := by
    intro i θ
    by_cases h : freq i.2 θ ∈ B <;> simp [h]
  simpa only [one_smul,hs] using he

theorem twist_eq_iff (v : E^2) (c : ℂ) (x : D.W) :
    D.twist v 0 x = c • x ↔ ∀ i : Block, ∀ᵐ θ ∂D.R.modelMeasure i.1,
      D.fourier x i θ ≠ 0 → e v (lead (freq i.2 θ)) = c := by
  have he := multiplier_eq_iff (fun i : Block => D.R.modelMeasure i.1) D.fourier
    (fun i θ => e (pack v (0 : Tail n)) (freq i.2 θ)) (x := x) (y := D.twist v 0 x)
    (D.fourier_twist v 0 x) c
  simpa only [exp_pack_zero] using he

theorem band_iff (v : ι → E^2) (c : ι → ℂ) (x : D.W) :
    D.cut (band n v c) x = x ↔ ∀ j, D.twist (v j) 0 x = c j • x := by
  rw [D.cut_eq_iff (closed_band _ _).measurableSet]
  constructor
  · intro h j
    rw [D.twist_eq_iff]
    intro i
    filter_upwards [h i] with θ hs hn
    exact (mem_band _ _ _).mp (hs hn) j
  · intro h i
    let C := fun j => {y : E^(n+2) | e (v j) (lead y) = c j}
    obtain ⟨T,hT,he⟩ := eq_closed_inter_countable C fun j =>
      isClosed_eq ((continuous_e (v j)).comp continuous_lead) continuous_const
    have : Countable T := hT.to_subtype
    have h' : ∀ᵐ θ ∂D.R.modelMeasure i.1, ∀ j : T,
        D.fourier x i θ ≠ 0 → freq i.2 θ ∈ C j :=
      ae_all_iff.2 fun j => (D.twist_eq_iff _ _ _).mp (h j) i
    filter_upwards [h'] with θ hs hn
    change freq i.2 θ ∈ ⋂ j, C j
    rw [← he]
    exact mem_iInter₂.mpr fun j hj => hs ⟨j,hj⟩ hn

theorem line_iff (v : E^2) (a : ℝ) (x : D.W) :
    D.line v a x = x ↔ ∀ s : ℝ, D.twist (s • v) 0 x = Cutoff.phase (s*a) • x := by
  unfold line
  rw [← band_line]
  exact D.band_iff _ _ _

theorem point_iff (z : E^2) (x : D.W) :
    D.point z x = x ↔ ∀ v, D.twist v 0 x = e v z • x := by
  unfold point
  rw [← band_point]
  exact D.band_iff _ _ _

theorem fixed_iff (v : E^2) (x : D.W) :
    D.fixed v x = x ↔ ∀ s : ℝ, D.twist (s • v) 0 x = x := by
  simpa only [fixed,mul_zero,Cutoff.phase_zero,one_smul] using D.line_iff v 0 x

theorem joint_iff (x : D.W) :
    D.joint x = x ↔ ∀ v, D.twist v 0 x = x := by
  simpa only [joint,e_zero_right,one_smul] using D.point_iff 0 x

theorem twist_commute_fixed (u : E^2) (m : Tail n) (v : E^2) :
    Commute (D.twist u m) (D.fixed v) :=
  D.twist_commute_cut u m (measurableSet_lineSet v 0)

theorem twist_commute_joint (u : E^2) (m : Tail n) :
    Commute (D.twist u m) D.joint :=
  D.twist_commute_cut u m (measurableSet_pointSet 0)

end Data

end RieszBases.Suspension
