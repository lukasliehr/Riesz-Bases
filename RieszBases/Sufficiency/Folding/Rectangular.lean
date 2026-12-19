module

public import RieszBases.Sufficiency.Folding.Scale

@[expose] public section

/-!
# Integer-lattice Riesz bases for rectangular step sets

The general statement `lattice_basis_step` uses finite comparison
grids. It applies to arbitrary Boolean combinations of the grid cells
and disregards null sets. The closed-box version `lattice_basis`
only requires almost-everywhere containment in the fundamental cell.
-/

open Set MeasureTheory Filter

noncomputable section
namespace RieszBases.Folding

variable {d N : ℕ}

local notation "E^" d => EuclideanSpace ℝ (Fin d)

/-- Membership is decided by finitely many coordinate comparisons. -/
def Rectangular (S : Set (E^d)) : Prop :=
  ∃ g : Fin d → Finset ℝ, ∀ x y : E^d,
    (∀ i, ∀ a ∈ g i, a ≤ x i ↔ a ≤ y i) → (x ∈ S ↔ y ∈ S)

private def clip (a : ℝ) : U :=
  if h : a ∈ Ico (0 : ℝ) 1 then ⟨a,h⟩ else ⟨0,le_rfl,zero_lt_one⟩

private theorem clip_le (a : ℝ) (x y : U) (h : clip a ≤ x ↔ clip a ≤ y) :
    a ≤ x.val ↔ a ≤ y.val := by
  by_cases ha : a ∈ Ico (0 : ℝ) 1
  · rw [clip,dite_eq_left ha] at h; exact h
  · by_cases h₁ : a ≤ 0
    · exact iff_of_true (h₁.trans x.property.1) (h₁.trans y.property.1)
    have h₂ : 1 ≤ a := not_lt.mp fun he => ha ⟨(not_le.mp h₁).le,he⟩
    exact iff_of_false (x.property.2.trans_le h₂).not_ge (y.property.2.trans_le h₂).not_ge

theorem Rectangular.grid {S : Set (E^d)} (h : Rectangular S) (hN : 0 < N) :
    ∃ g, OnGrid g (scaledEmbed N ⁻¹' S) := by
  classical
  obtain ⟨r,hr⟩ := h
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  let g : Grid d := fun i => (r i).image (fun a => clip (N*a))
  refine ⟨g, fun x y hxy => hr (scaledEmbed N x) (scaledEmbed N y) ?_⟩
  intro i a ha
  have hc : clip (N*a) ∈ g i := Finset.mem_image_of_mem _ ha
  have he := Finset.ext_iff.mp (hxy i) (clip (N*a))
  simp only [cuts,Finset.mem_filter,hc,true_and] at he
  change a ≤ (N : ℝ)⁻¹ * (x i).val ↔ a ≤ (N : ℝ)⁻¹ * (y i).val
  rw [← div_eq_inv_mul,← div_eq_inv_mul,le_div_iff₀ hn,le_div_iff₀ hn,mul_comm a]
  exact clip_le _ _ _ he

theorem Rectangular.iUnion {ι : Type*} [Finite ι] {S : ι → Set (E^d)}
    (h : ∀ i, Rectangular (S i)) : Rectangular (⋃ i, S i) := by
  classical
  let := Fintype.ofFinite ι
  choose g hg using h
  refine ⟨fun k => Finset.univ.biUnion (fun i => g i k),fun x y he => ?_⟩
  simp only [Set.mem_iUnion]
  exact exists_congr fun i => hg i x y fun k a ha =>
    he k a (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩)

def boxIco (a b : Fin d → ℝ) : Set (E^d) :=
  {x | ∀ i, a i ≤ x i ∧ x i < b i}

theorem rectangular_boxIco (a b : Fin d → ℝ) : Rectangular (boxIco a b) := by
  classical
  refine ⟨fun i => {a i,b i},fun x y he => forall_congr' fun i => ?_⟩
  exact and_congr (he i _ (Finset.mem_insert_self _ _))
    (by rw [← not_le,← not_le,he i (b i) (by simp)])

theorem boxIco_ae_eq_box (a b : Fin d → ℝ) :
    boxIco a b =ᵐ[volume] box a b := by
  have h := Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Fin d => (volume : Measure ℝ))
    (f := a) (g := b)
  have he := (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.preimage_ae_eq h
  have h₁ : boxIco a b = WithLp.ofLp ⁻¹' (Set.univ.pi fun i => Ico (a i) (b i)) := by
    ext x; simp [boxIco]
  have h₂ : box a b = WithLp.ofLp ⁻¹' Icc a b := by
    ext x; simp [box,Pi.le_def,forall_and]
  rw [h₁,h₂]
  exact he


/-- Kozma–Nitzan for sets in a lattice cell described, up to null sets,
by finitely many coordinate comparisons. -/
theorem lattice_basis_step (hN : 0 < N) {K S : Set (E^d)}
    (hK : K =ᵐ[volume] S) (hS : Rectangular S)
    (hc : ∀ᵐ x ∂volume, x ∈ K → x ∈ cell N d) :
    ∃ Γ : Set (Fin d → ℤ), IsRieszFamily (volume.restrict K)
      (fun n : Γ => e ((N : ℝ) • intVec n)) := by
  obtain ⟨g,hg⟩ := hS.grid hN
  have he : K =ᵐ[volume] (S ∩ cell N d) := by
    filter_upwards [hK,hc] with x hx hcx
    exact propext ⟨fun h => ⟨hx ▸ h,hcx h⟩,fun h => hx.symm ▸ h.1⟩
  rw [Measure.restrict_congr_set he]
  exact lattice_basis_onGrid hN S hg

/-- A common lattice works for arbitrary finite unions of boxes. -/
theorem lattice_basis (hN : 0 < N) {ι : Type*} [Finite ι] {K : Set (E^d)}
    {a b : ι → Fin d → ℝ}
    (hK : K =ᵐ[volume] ⋃ i, box (a i) (b i))
    (hc : ∀ᵐ x ∂volume, x ∈ K → x ∈ cell N d) :
    ∃ Γ : Set (Fin d → ℤ), IsRieszFamily (volume.restrict K)
      (fun n : Γ => e ((N : ℝ) • intVec n)) := by
  refine lattice_basis_step hN (hK.trans ?_)
    (Rectangular.iUnion (fun i => rectangular_boxIco (a i) (b i))) hc
  have he : ∀ᵐ x ∂volume, ∀ i, (boxIco (a i) (b i)) x = (box (a i) (b i)) x :=
    ae_all_iff.mpr fun i => boxIco_ae_eq_box _ _
  filter_upwards [he] with x hx
  exact propext (by simp only [Set.mem_iUnion]; exact exists_congr fun i => iff_of_eq (hx i).symm)

end RieszBases.Folding
