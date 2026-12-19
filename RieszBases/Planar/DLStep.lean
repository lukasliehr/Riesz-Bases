module

public import RieszBases.Planar.DLGeom

@[expose] public section

/-!
# The Debernardi–Lev step: analysis

* `integral_conj_e_mul_Dop`: the translation formula `∫ conj(e_ξ) Dop h = sin(π ξ₁) ∫ conj(e_ξ) h`;
* `isCompleteIn_thicken`: Step 3 (completeness);
* `lower_thicken`: Step 5 (lower Riesz bound);
* `good_normalized`: Lemma `lem:dlnormal`.
-/

open MeasureTheory Set Finset Filter Complex
open scoped ComplexConjugate ENNReal Real

namespace RieszBases

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### The translation formula -/

theorem e_neg_neg (ξ x : E2) : e (-ξ) (-x) = e ξ x := by
  simp [e]

theorem integral_conj_e_mul_comp_add (h : E2 → ℂ) (ξ c : E2) :
    ∫ z, conj (e ξ z) * h (z + c) = e ξ c * ∫ z, conj (e ξ z) * h z := by
  have h1 := integral_add_right_eq_self (μ := volume) (fun w => conj (e ξ (w - c)) * h w) c
  simp only [add_sub_cancel_right] at h1
  rw [h1]
  have hpt : ∀ w, conj (e ξ (w - c)) * h w = e ξ c * (conj (e ξ w) * h w) := by
    intro w
    rw [sub_eq_add_neg, e_add_right, map_mul, conj_e ξ (-c), e_neg_neg]
    ring
  simp_rw [hpt]
  exact integral_const_mul _ _

theorem e_smul_e2 (ξ : E2) (t : ℝ) : e ξ (t • e2) = Complex.exp (2 * π * I * (t * ξ 1)) := by
  have := e_add_smul_e2 ξ 0 t
  rwa [zero_add, e_zero_right, one_mul] at this

theorem integrable_conj_e_mul {h : E2 → ℂ} (hh : Integrable h) (ξ : E2) :
    Integrable (fun z => conj (e ξ z) * h z) :=
  hh.bdd_mul (c := 1) ((Complex.continuous_conj.comp (continuous_e ξ)).aestronglyMeasurable)
    (Eventually.of_forall fun z => by simp [norm_e])

theorem integrable_comp_add {h : E2 → ℂ} (hh : Integrable h) (c : E2) :
    Integrable (fun z => h (z + c)) :=
  (measurePreserving_add_right volume c).integrable_comp_of_integrable hh

theorem memLp_comp_add {h : E2 → ℂ} (hh : MemLp h 2 volume) (c : E2) :
    MemLp (fun z => h (z + c)) 2 volume :=
  hh.comp_measurePreserving (measurePreserving_add_right volume c)

/-- **Translation formula** (Lemma `lem:transl`). -/
theorem integral_conj_e_mul_Dop {h : E2 → ℂ} (hh : Integrable h) (ξ : E2) :
    ∫ z, conj (e ξ z) * Dop h z = (Real.sin (π * ξ 1) : ℂ) * ∫ z, conj (e ξ z) * h z := by
  have hI : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  have hpt : ∀ z, conj (e ξ z) * Dop h z = (2 * I)⁻¹ *
      (conj (e ξ z) * h (z + (1 / 2 : ℝ) • e2) - conj (e ξ z) * h (z + -((1 / 2 : ℝ) • e2))) := by
    intro z
    unfold Dop
    rw [← sub_eq_add_neg]
    field_simp
  simp_rw [hpt]
  rw [integral_const_mul]
  have hint' : ∀ c : E2, Integrable (fun z => conj (e ξ z) * h (z + c)) := fun c =>
    integrable_conj_e_mul (integrable_comp_add hh c) ξ
  rw [integral_sub (hint' _) (hint' _), integral_conj_e_mul_comp_add,
    integral_conj_e_mul_comp_add, ← sub_mul, ← mul_assoc]
  congr 1
  rw [e_smul_e2, show -((1 / 2 : ℝ) • e2) = (-(1 / 2 : ℝ)) • e2 by rw [neg_smul], e_smul_e2,
    Complex.ofReal_sin]
  have h1 : Complex.exp (2 * ↑π * I * (↑(1 / 2 : ℝ) * ↑(ξ 1))) =
      Complex.exp (↑(π * ξ 1) * I) := by
    congr 1; push_cast; ring
  have h2 : Complex.exp (2 * ↑π * I * (↑(-(1 / 2) : ℝ) * ↑(ξ 1))) =
      Complex.exp (-↑(π * ξ 1) * I) := by
    congr 1; push_cast; ring
  rw [h1, h2, Complex.sin]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ### Integrability of the decomposition -/

theorem continuous_coord_one : Continuous fun w : E2 => w 1 := by fun_prop

theorem measurableSet_half : MeasurableSet {w : E2 | 1 / 2 ≤ w 1} :=
  measurableSet_le measurable_const continuous_coord_one.measurable

theorem memLp_comp_sub {h : E2 → ℂ} (hh : MemLp h 2 volume) (c : E2) :
    MemLp (fun z => h (z - c)) 2 volume := by
  simpa [sub_eq_add_neg] using memLp_comp_add hh (-c)

theorem integrable_comp_sub {h : E2 → ℂ} (hh : Integrable h) (c : E2) :
    Integrable (fun z => h (z - c)) := by
  simpa [sub_eq_add_neg] using integrable_comp_add hh (-c)

theorem hDec_eq_indicator (N : ℕ) (F : E2 → ℂ) : hDec N F = fun w =>
    {w : E2 | 1 / 2 ≤ w 1}.indicator
        (fun w => -2 * I * ∑ k ∈ range N, F (w + ((k : ℝ) + 1 / 2) • e2)) w +
      {w : E2 | 1 / 2 ≤ w 1}ᶜ.indicator
        (fun w => 2 * I * ∑ k ∈ range N, F (w - ((k : ℝ) + 1 / 2) • e2)) w := by
  funext w
  by_cases hw : 1 / 2 ≤ w 1
  · have : w ∉ {w : E2 | 1 / 2 ≤ w 1}ᶜ := by simpa using hw
    rw [indicator_of_mem (show w ∈ {w : E2 | 1 / 2 ≤ w 1} from hw), indicator_of_notMem this,
      add_zero]
    unfold hDec
    rw [ite_eq_left hw]
  · have : w ∈ {w : E2 | 1 / 2 ≤ w 1}ᶜ := by simpa using hw
    rw [indicator_of_notMem (show w ∉ {w : E2 | 1 / 2 ≤ w 1} from hw), indicator_of_mem this,
      zero_add]
    unfold hDec
    rw [ite_eq_right hw]

theorem memLp_hDec {F : E2 → ℂ} (hF : MemLp F 2 volume) (N : ℕ) :
    MemLp (hDec N F) 2 volume := by
  rw [hDec_eq_indicator]
  refine MemLp.add ?_ ?_
  · refine MemLp.indicator measurableSet_half.nullMeasurableSet ?_
    exact (memLp_finsetSum (range N) fun k _ => memLp_comp_add hF _).const_mul _
  · refine MemLp.indicator measurableSet_half.compl.nullMeasurableSet ?_
    exact (memLp_finsetSum (range N) fun k _ => memLp_comp_sub hF _).const_mul _

theorem integrable_hDec {F : E2 → ℂ} (hF : Integrable F) (N : ℕ) : Integrable (hDec N F) := by
  rw [hDec_eq_indicator]
  refine Integrable.add ?_ ?_
  · refine Integrable.indicator ?_ measurableSet_half
    exact (integrable_finsetSum (range N) fun k _ => integrable_comp_add hF _).const_mul _
  · refine Integrable.indicator ?_ measurableSet_half.compl
    exact (integrable_finsetSum (range N) fun k _ => integrable_comp_sub hF _).const_mul _

theorem memLp_Dop {h : E2 → ℂ} (hh : MemLp h 2 volume) : MemLp (Dop h) 2 volume := by
  have := ((memLp_comp_add hh ((1 / 2 : ℝ) • e2)).sub
    (memLp_comp_sub hh ((1 / 2 : ℝ) • e2))).const_mul (2 * I)⁻¹
  have e : Dop h = fun z => (2 * I)⁻¹ * (((fun z => h (z + (1 / 2 : ℝ) • e2)) -
      fun z => h (z - (1 / 2 : ℝ) • e2)) z) := by
    funext z; simp [Dop, div_eq_inv_mul]
  rw [e]
  exact this

theorem integrable_Dop {h : E2 → ℂ} (hh : Integrable h) : Integrable (Dop h) :=
  ((integrable_comp_add hh _).sub (integrable_comp_sub hh _)).div_const _

theorem sqrt_integral_Dop_le {h : E2 → ℂ} (hh : MemLp h 2 volume) :
    Real.sqrt (∫ z, ‖Dop h z‖ ^ 2) ≤ Real.sqrt (∫ z, ‖h z‖ ^ 2) := by
  set c : E2 := (1 / 2 : ℝ) • e2 with hc
  have htr : ∀ c' : E2, ∫ z, ‖h (z + c')‖ ^ 2 = ∫ z, ‖h z‖ ^ 2 := fun c' =>
    integral_add_right_eq_self (fun z => ‖h z‖ ^ 2) c'
  have hpt : ∀ z, ‖Dop h z‖ ^ 2 = (1 / 2) ^ 2 * ‖h (z + c) + -h (z + -c)‖ ^ 2 := by
    intro z
    unfold Dop
    rw [norm_div, norm_mul, Complex.norm_I, ← sub_eq_add_neg, ← sub_eq_add_neg]
    simp only [Complex.norm_ofNat]
    ring
  have hA := memLp_comp_add hh c
  have hB : MemLp (fun z => -h (z + -c)) 2 volume := (memLp_comp_add hh (-c)).neg
  have htri := sqrt_integral_add_le hA hB
  simp only [norm_neg] at htri
  rw [htr, htr] at htri
  simp_rw [hpt]
  rw [integral_const_mul, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  linarith

theorem integral_conj_mul_indicator {A : Set E2} (hA : MeasurableSet A) (φ G : E2 → ℂ) :
    ∫ z, conj (φ z) * A.indicator G z = ∫ z in A, conj (φ z) * G z := by
  rw [← integral_indicator hA]
  congr 1
  funext z
  by_cases hz : z ∈ A <;> simp [hz]

theorem integral_norm_indicator_sq {A : Set E2} (hA : MeasurableSet A) (G : E2 → ℂ) :
    ∫ z, ‖A.indicator G z‖ ^ 2 = ∫ z in A, ‖G z‖ ^ 2 := by
  rw [← integral_indicator hA]
  congr 1
  funext z
  by_cases hz : z ∈ A <;> simp [hz]

theorem sin_pi_intVec (n : Fin 2 → ℤ) : Real.sin (π * (intVec n) 1) = 0 := by
  simp only [intVec]
  rw [mul_comm]
  exact Real.sin_int_mul_pi (n 1)

/-! ### Completeness (Step 3) -/

/-- **Step 3** of Lemma `lem:dlnormal`: completeness of `ℤ² ∪ ξ''` in `L²(Z' + [-e₂/2, e₂/2])`. -/
theorem isCompleteIn_thicken {Z' : Set E2} (hc : IsCompact Z') (hcv : Convex ℝ Z')
    (hN1 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → pt s (1 / 2) ∈ Z') (hN2 : ∀ z ∈ Z', 0 ≤ z 0 ∧ z 0 ≤ 1)
    {a : ℝ} (ha : ∀ z ∈ Z', |z 1| ≤ a) {ι' : Type*} {ξ'' : ι' → E2}
    (hcomp : IsCompleteIn (volume.restrict Z') (fun i => e (ξ'' i)))
    (hsin : ∀ i, Real.sin (π * ξ'' i 1) ≠ 0) :
    IsCompleteIn (volume.restrict (thicken Z')) (fun s => e (Sum.elim intVec ξ'' s)) := by
  intro f hf hf0
  set Z := thicken Z' with hZ
  have hZc : IsCompact Z := isCompact_thicken hc
  have hZm : MeasurableSet Z := hZc.isClosed.measurableSet
  have hZ'm : MeasurableSet Z' := hc.isClosed.measurableSet
  have : IsFiniteMeasure (volume.restrict Z) :=
    isFiniteMeasure_restrict.2 hZc.measure_lt_top.ne
  set F := Z.indicator f with hFdef
  have hFmem : MemLp F 2 volume := (memLp_indicator_iff_restrict hZm.nullMeasurableSet).2 hf
  have hFint : Integrable F := (integrable_indicator_iff hZm).2 (hf.integrable (by norm_num))
  have hF0 : ∀ z ∉ Z, F z = 0 := fun z hz => indicator_of_notMem hz f
  obtain ⟨N, hN⟩ := exists_nat_ge (a + 1)
  set h := hDec N F with hhdef
  set g := fun z => F z - Dop h z with hgdef
  have hh0 : ∀ w ∉ Z', h w = 0 := fun w hw => hDec_eq_zero hcv hN1 hN2 hF0 N hw
  have hg0 : ∀ z ∉ unitCube 2, g z = 0 := fun z hz => sub_Dop_hDec_eq_zero hN2 ha hF0 hN hz
  have hhint : Integrable h := integrable_hDec hFint N
  have hhmem : MemLp h 2 volume := memLp_hDec hFmem N
  have hDint : Integrable (Dop h) := integrable_Dop hhint
  have hgint : Integrable g := hFint.sub hDint
  have hgmem : MemLp g 2 volume := hFmem.sub (memLp_Dop hhmem)
  have hcoefF : ∀ ξ, ∫ z, conj (e ξ z) * F z = ∫ z in Z, conj (e ξ z) * f z := fun ξ =>
    integral_conj_mul_indicator hZm (e ξ) f
  have hsplit : ∀ ξ, ∫ z, conj (e ξ z) * F z =
      (∫ z, conj (e ξ z) * g z) + (Real.sin (π * ξ 1) : ℂ) * ∫ z, conj (e ξ z) * h z := by
    intro ξ
    rw [← integral_conj_e_mul_Dop hhint,
      ← integral_add (integrable_conj_e_mul hgint ξ) (integrable_conj_e_mul hDint ξ)]
    congr 1
    funext z
    simp only [hgdef]
    ring
  -- (3e) `g = 0`
  have hgQ : g =ᵐ[volume] 0 := by
    have hgQ' : g =ᵐ[volume.restrict (unitCube 2)] 0 := by
      refine isRieszFamily_unitCube.complete g (hgmem.restrict (unitCube 2)) fun n => ?_
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z hz => by simp only [hg0 z hz, mul_zero])]
      have h1 := hsplit (intVec n)
      have h2 := hf0 (Sum.inl n)
      simp only [Sum.elim_inl] at h2
      rw [hcoefF, h2, sin_pi_intVec, Complex.ofReal_zero, zero_mul, add_zero] at h1
      exact h1.symm
    rw [EventuallyEq, ae_restrict_iff' measurableSet_unitCube] at hgQ'
    filter_upwards [hgQ'] with z hz
    by_cases hzQ : z ∈ unitCube 2
    · exact hz hzQ
    · exact hg0 z hzQ
  -- (3f) `h = 0`
  have hhZ : h =ᵐ[volume] 0 := by
    have hhZ' : h =ᵐ[volume.restrict Z'] 0 := by
      refine hcomp h (hhmem.restrict Z') fun i => ?_
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z hz => by simp only [hh0 z hz, mul_zero])]
      have h1 := hsplit (ξ'' i)
      have h2 := hf0 (Sum.inr i)
      simp only [Sum.elim_inr] at h2
      have hg' : ∫ z, conj (e (ξ'' i) z) * g z = 0 := by
        rw [integral_congr_ae (hgQ.mono fun z hz => by simp only [hz, Pi.zero_apply, mul_zero] :
          (fun z => conj (e (ξ'' i) z) * g z) =ᵐ[volume] fun _ => (0 : ℂ))]
        exact integral_zero _ _
      rw [hcoefF, h2, hg', zero_add] at h1
      have hs : (Real.sin (π * ξ'' i 1) : ℂ) ≠ 0 := by exact_mod_cast hsin i
      exact (mul_eq_zero.1 h1.symm).resolve_left hs
    rw [EventuallyEq, ae_restrict_iff' hZ'm] at hhZ'
    filter_upwards [hhZ'] with z hz
    by_cases hzZ : z ∈ Z'
    · exact hz hzZ
    · exact hh0 z hzZ
  -- conclusion
  have hDh : Dop h =ᵐ[volume] 0 := by
    have h1 := (measurePreserving_add_right volume ((1 / 2 : ℝ) • e2)).quasiMeasurePreserving.ae_eq_comp
      hhZ
    have h2 := (measurePreserving_sub_right volume ((1 / 2 : ℝ) • e2)).quasiMeasurePreserving.ae_eq_comp
      hhZ
    filter_upwards [h1, h2] with z hz1 hz2
    simp only [Function.comp_apply, Pi.zero_apply] at hz1 hz2
    unfold Dop
    rw [hz1, hz2]
    simp
  have hF : F =ᵐ[volume] 0 := by
    filter_upwards [hgQ, hDh] with z hz1 hz2
    have : F z = g z + Dop h z := by simp [hgdef]
    rw [this, hz1, hz2]
    simp
  rw [EventuallyEq, ae_restrict_iff' hZm]
  filter_upwards [hF] with z hz hzZ
  simpa [hFdef, hzZ] using hz

/-! ### The lower Riesz bound (Step 5) -/

theorem isBounded_unitCube2 : Bornology.IsBounded (unitCube 2) :=
  isBounded_of_abs_coord_le 1 fun x hx i => by
    have := hx i
    rw [abs_le]; constructor <;> linarith [this.1, this.2]

/-- **Step 5** of Lemma `lem:dlnormal`: the lower Riesz bound of `ℤ² ∪ ξ''` on
`Z' + [-e₂/2, e₂/2]`. -/
theorem lower_thicken {Z' : Set E2} (hc : IsCompact Z')
    (hN1 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → pt s (1 / 2) ∈ Z')
    {ι' : Type*} {ξ'' : ι' → E2} {α'' β'' : ℝ} (hα'' : 0 < α'')
    (hRB : RieszBounds (volume.restrict Z') (fun i => e (ξ'' i)) α'' β'')
    (hLB : LocBessel ξ'') {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hsin : ∀ i, s₀ ≤ |Real.sin (π * ξ'' i 1)|) :
    ∃ α : ℝ, 0 < α ∧ ∀ (S : Finset ((Fin 2 → ℤ) ⊕ ι')) (c : (Fin 2 → ℤ) ⊕ ι' → ℂ),
      α * ∑ s ∈ S, ‖c s‖ ^ 2 ≤
        ∫ x in thicken Z', ‖∑ s ∈ S, c s * e (Sum.elim intVec ξ'' s) x‖ ^ 2 := by
  classical
  set Z := thicken Z' with hZ
  have hZc : IsCompact Z := isCompact_thicken hc
  have hZm : MeasurableSet Z := hZc.isClosed.measurableSet
  have hZ'm : MeasurableSet Z' := hc.isClosed.measurableSet
  have hQm : MeasurableSet (unitCube 2) := measurableSet_unitCube
  have hQZ : unitCube 2 ⊆ Z := unitCube_subset_thicken hN1
  have hQfin : IsFiniteMeasure (volume.restrict (unitCube 2)) :=
    isFiniteMeasure_restrict.2 isBounded_unitCube2.measure_lt_top.ne
  have hZ'fin : IsFiniteMeasure (volume.restrict Z') :=
    isFiniteMeasure_restrict.2 hc.measure_lt_top.ne
  have hZfin : IsFiniteMeasure (volume.restrict Z) :=
    isFiniteMeasure_restrict.2 hZc.measure_lt_top.ne
  obtain ⟨βQ, hβQ0, hβQ⟩ := hLB (unitCube 2) hQm isBounded_unitCube2
  set K := 2 * (1 + βQ) / (α'' * s₀ ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  set C := 1 + Real.sqrt K with hC
  have hC0 : 0 < C := by positivity
  refine ⟨(C ^ 2)⁻¹, by positivity, fun S c => ?_⟩
  -- splitting `S`
  set S₁ := S.toLeft with hS₁
  set S₂ := S.toRight with hS₂
  set c₁ : (Fin 2 → ℤ) → ℂ := fun n => c (Sum.inl n) with hc₁
  set c₂ : ι' → ℂ := fun i => c (Sum.inr i) with hc₂
  set W := ∑ s ∈ S, ‖c s‖ ^ 2 with hW
  set W₁ := ∑ n ∈ S₁, ‖c₁ n‖ ^ 2 with hW₁
  set W₂ := ∑ i ∈ S₂, ‖c₂ i‖ ^ 2 with hW₂
  have hWsplit : W = W₁ + W₂ := by
    rw [hW]
    conv_lhs => rw [← S.toLeft_disjSum_toRight]
    rw [Finset.sum_disjSum]
  have hW₁0 : 0 ≤ W₁ := sum_nonneg fun _ _ => sq_nonneg _
  have hW₂0 : 0 ≤ W₂ := sum_nonneg fun _ _ => sq_nonneg _
  -- the function `g` on the unit square
  set G₁ : E2 → ℂ := fun z => ∑ n ∈ S₁, c₁ n * e (intVec n) z with hG₁
  set g : E2 → ℂ := (unitCube 2).indicator G₁ with hg
  have hg0 : ∀ z ∉ unitCube 2, g z = 0 := fun z hz => indicator_of_notMem hz _
  have hgmem : MemLp g 2 volume :=
    (memLp_indicator_iff_restrict hQm.nullMeasurableSet).2 (memLp_sum_e _ S₁ c₁ intVec)
  have hgint : Integrable g :=
    (integrable_indicator_iff hQm).2 ((memLp_sum_e _ S₁ c₁ intVec).integrable (by norm_num))
  have hφQ : ∀ n : Fin 2 → ℤ, MemLp (e (intVec n)) 2 (volume.restrict (unitCube 2)) :=
    fun n => memLp_e _ _
  have hgcoef : ∀ m ∈ S₁, ∫ z, conj (e (intVec m) z) * g z = c₁ m := by
    intro m hm
    rw [integral_conj_mul_indicator hQm, integral_conj_mul_sum hφQ (hφQ m) S₁ c₁]
    simp_rw [integral_unitCube_conj_e_mul_e]
    simp [hm]
  have hG₁norm : ∫ z in unitCube 2, ‖G₁ z‖ ^ 2 = W₁ :=
    integral_norm_sum_sq_of_orthonormal hφQ integral_unitCube_conj_e_mul_e S₁ c₁
  have hgnorm : ∫ z, ‖g z‖ ^ 2 = W₁ := by
    rw [integral_norm_indicator_sq hQm, hG₁norm]
  -- the numbers `γ`
  set γ : ι' → ℂ := fun i => ∫ z, conj (e (ξ'' i) z) * g z with hγ
  have hγQ : ∀ i, γ i = ∫ z in unitCube 2, conj (e (ξ'' i) z) * G₁ z := fun i =>
    integral_conj_mul_indicator hQm _ _
  have hγbound : ∑ i ∈ S₂, ‖γ i‖ ^ 2 ≤ βQ * W₁ := by
    have h1 := bessel_fun (μ := volume.restrict (unitCube 2)) (fun i => memLp_e _ (ξ'' i)) hβQ0
      hβQ (memLp_sum_e _ S₁ c₁ intVec) S₂
    rw [hG₁norm] at h1
    simp_rw [hγQ]
    exact h1
  -- the values `v`
  have hsinpos : ∀ i, 0 < |Real.sin (π * ξ'' i 1)| := fun i => hs₀.trans_le (hsin i)
  have hsin0 : ∀ i, (Real.sin (π * ξ'' i 1) : ℂ) ≠ 0 := fun i => by
    exact_mod_cast abs_pos.1 (hsinpos i)
  set v : ι' → ℂ := fun i => (c₂ i - γ i) / (Real.sin (π * ξ'' i 1) : ℂ) with hv
  have hvbound : ∑ i ∈ S₂, ‖v i‖ ^ 2 ≤ K * α'' * W := by
    have hpt : ∀ i, ‖v i‖ ^ 2 ≤ (2 / s₀ ^ 2) * (‖c₂ i‖ ^ 2 + ‖γ i‖ ^ 2) := by
      intro i
      have hs : s₀ ≤ ‖(Real.sin (π * ξ'' i 1) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hsin i
      have hvi : ‖v i‖ = ‖c₂ i - γ i‖ / ‖(Real.sin (π * ξ'' i 1) : ℂ)‖ := by
        rw [hv, norm_div]
      have hsub : ‖c₂ i - γ i‖ ^ 2 ≤ 2 * (‖c₂ i‖ ^ 2 + ‖γ i‖ ^ 2) := by
        have h1 := norm_sub_le (c₂ i) (γ i)
        have h2 : ‖c₂ i - γ i‖ ^ 2 ≤ (‖c₂ i‖ + ‖γ i‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖c₂ i‖ - ‖γ i‖)]
      have hspos : 0 < ‖(Real.sin (π * ξ'' i 1) : ℂ)‖ := hs₀.trans_le hs
      rw [hvi, div_pow, div_le_iff₀ (by positivity)]
      have hA : 0 ≤ ‖c₂ i‖ ^ 2 + ‖γ i‖ ^ 2 := by positivity
      have h3 : 1 ≤ ‖(Real.sin (π * ξ'' i 1) : ℂ)‖ ^ 2 / s₀ ^ 2 := by
        rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ hs₀.le hs 2
      have h4 : (2 / s₀ ^ 2) * (‖c₂ i‖ ^ 2 + ‖γ i‖ ^ 2) * ‖(Real.sin (π * ξ'' i 1) : ℂ)‖ ^ 2 =
          2 * (‖c₂ i‖ ^ 2 + ‖γ i‖ ^ 2) * (‖(Real.sin (π * ξ'' i 1) : ℂ)‖ ^ 2 / s₀ ^ 2) := by
        field_simp
      rw [h4]
      nlinarith
    calc ∑ i ∈ S₂, ‖v i‖ ^ 2 ≤ ∑ i ∈ S₂, (2 / s₀ ^ 2) * (‖c₂ i‖ ^ 2 + ‖γ i‖ ^ 2) :=
          sum_le_sum fun i _ => hpt i
      _ = (2 / s₀ ^ 2) * (W₂ + ∑ i ∈ S₂, ‖γ i‖ ^ 2) := by rw [← mul_sum, sum_add_distrib]
      _ ≤ (2 / s₀ ^ 2) * (W₂ + βQ * W₁) := by
          gcongr
      _ ≤ K * α'' * W := by
          have hKα : K * α'' = 2 * (1 + βQ) / s₀ ^ 2 := by rw [hK]; field_simp
          rw [hKα, hWsplit]
          have h5 : 2 / s₀ ^ 2 * (W₂ + βQ * W₁) ≤ 2 / s₀ ^ 2 * ((1 + βQ) * (W₁ + W₂)) := by
            gcongr
            nlinarith
          calc 2 / s₀ ^ 2 * (W₂ + βQ * W₁) ≤ 2 / s₀ ^ 2 * ((1 + βQ) * (W₁ + W₂)) := h5
            _ = 2 * (1 + βQ) / s₀ ^ 2 * (W₁ + W₂) := by ring
  -- the function `h` on `Z'`
  obtain ⟨b, hb1, hb2⟩ := exists_interp_fun (μ := volume.restrict Z')
    (fun i => memLp_e _ (ξ'' i)) hα'' (fun S c => (hRB S c).1) S₂ v
  set H₀ : E2 → ℂ := fun z => ∑ j ∈ S₂, b j * e (ξ'' j) z with hH₀
  set h : E2 → ℂ := Z'.indicator H₀ with hh
  have hh0 : ∀ z ∉ Z', h z = 0 := fun z hz => indicator_of_notMem hz _
  have hhmem : MemLp h 2 volume :=
    (memLp_indicator_iff_restrict hZ'm.nullMeasurableSet).2 (memLp_sum_e _ S₂ b ξ'')
  have hhint : Integrable h :=
    (integrable_indicator_iff hZ'm).2 ((memLp_sum_e _ S₂ b ξ'').integrable (by norm_num))
  have hhcoef : ∀ i ∈ S₂, ∫ z, conj (e (ξ'' i) z) * h z = v i := fun i hi => by
    rw [integral_conj_mul_indicator hZ'm]
    exact hb1 i hi
  have hhnorm : ∫ z, ‖h z‖ ^ 2 ≤ α''⁻¹ * ∑ i ∈ S₂, ‖v i‖ ^ 2 := by
    rw [integral_norm_indicator_sq hZ'm]
    exact hb2
  -- the function `f`
  set f : E2 → ℂ := fun z => g z + Dop h z with hf
  have hDint : Integrable (Dop h) := integrable_Dop hhint
  have hDmem : MemLp (Dop h) 2 volume := memLp_Dop hhmem
  have hfmem : MemLp f 2 volume := hgmem.add hDmem
  have hf0 : ∀ z ∉ Z, f z = 0 := by
    intro z hz
    have hgz : g z = 0 := hg0 z fun hq => hz (hQZ hq)
    have h1 : h (z + (1 / 2 : ℝ) • e2) = 0 := hh0 _ fun hm => hz (by
      have := sub_half_mem_thicken hm
      rwa [add_sub_cancel_right] at this)
    have h2 : h (z - (1 / 2 : ℝ) • e2) = 0 := hh0 _ fun hm => hz (by
      have := add_half_mem_thicken hm
      rwa [sub_add_cancel] at this)
    simp only [hf, hgz, Dop, h1, h2, sub_zero, zero_div, add_zero]
  have hfcoef : ∀ s ∈ S, ∫ x in Z, conj (e (Sum.elim intVec ξ'' s) x) * f x = c s := by
    intro s hs
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => by simp only [hf0 z hz, mul_zero])]
    have hadd : ∫ x, conj (e (Sum.elim intVec ξ'' s) x) * f x =
        (∫ x, conj (e (Sum.elim intVec ξ'' s) x) * g x) +
          ∫ x, conj (e (Sum.elim intVec ξ'' s) x) * Dop h x := by
      rw [← integral_add (integrable_conj_e_mul hgint _) (integrable_conj_e_mul hDint _)]
      congr 1
      funext x
      simp only [hf]
      ring
    rw [hadd, integral_conj_e_mul_Dop hhint]
    cases s with
    | inl n =>
      have hn : n ∈ S₁ := by simpa [hS₁] using hs
      simp only [Sum.elim_inl]
      rw [hgcoef n hn, sin_pi_intVec, Complex.ofReal_zero, zero_mul, add_zero]
    | inr i =>
      have hi : i ∈ S₂ := by simpa [hS₂] using hs
      simp only [Sum.elim_inr]
      rw [hhcoef i hi]
      change γ i + _ * v i = c₂ i
      have hs := hsin0 i
      have hcancel : (Real.sin (π * ξ'' i 1) : ℂ) * v i = c₂ i - γ i := by
        rw [hv]
        field_simp
      rw [hcancel]
      ring
  have hfnorm : Real.sqrt (∫ x in Z, ‖f x‖ ^ 2) ≤ C * Real.sqrt W := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => by simp only [hf0 z hz, norm_zero]; norm_num)]
    have h1 := sqrt_integral_add_le hgmem hDmem
    have h2 := sqrt_integral_Dop_le hhmem
    have h3 : Real.sqrt (∫ z, ‖g z‖ ^ 2) ≤ Real.sqrt W := by
      rw [hgnorm]; exact Real.sqrt_le_sqrt (by linarith)
    have h4 : Real.sqrt (∫ z, ‖h z‖ ^ 2) ≤ Real.sqrt K * Real.sqrt W := by
      rw [← Real.sqrt_mul hK0]
      apply Real.sqrt_le_sqrt
      calc ∫ z, ‖h z‖ ^ 2 ≤ α''⁻¹ * ∑ i ∈ S₂, ‖v i‖ ^ 2 := hhnorm
        _ ≤ α''⁻¹ * (K * α'' * W) := mul_le_mul_of_nonneg_left hvbound (by positivity)
        _ = K * W := by field_simp
    calc Real.sqrt (∫ x, ‖f x‖ ^ 2) ≤
          Real.sqrt (∫ z, ‖g z‖ ^ 2) + Real.sqrt (∫ z, ‖Dop h z‖ ^ 2) := h1
      _ ≤ Real.sqrt W + Real.sqrt K * Real.sqrt W := by linarith
      _ = C * Real.sqrt W := by rw [hC]; ring
  have hmain := sum_sq_le_of_interp (μ := volume.restrict Z)
    (fun s => memLp_e _ (Sum.elim intVec ξ'' s)) S c (hfmem.restrict Z) hfcoef hC0.le hfnorm
  rw [inv_mul_le_iff₀ (by positivity)]
  exact hmain

/-! ### Lemma `lem:dlnormal` -/

/-- **The Debernardi–Lev step, normalized** (Lemma `lem:dlnormal`). -/
theorem good_normalized {Z' : Set E2} (hc : IsCompact Z') (hcv : Convex ℝ Z')
    (hN1 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → pt s (1 / 2) ∈ Z') (hN2 : ∀ z ∈ Z', 0 ≤ z 0 ∧ z 0 ≤ 1)
    (hgood : Good Z') : Good (thicken Z') := by
  obtain ⟨ι', ξ', hR', hLB'⟩ := hgood
  obtain ⟨α', β', hα', hα'β', hb'⟩ := hR'.bounds
  -- a bound for the coordinates on `Z'`
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall 0
  set a := |R| + 1 with ha
  have ha1 : 1 ≤ a := by linarith [abs_nonneg R]
  have hcoord : ∀ z ∈ Z', ∀ j, |z j| ≤ a := fun z hz j => by
    have h1 := hR hz
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    linarith [abs_coord_le_norm z j, le_abs_self R]
  have hZ'fin : IsFiniteMeasure (volume.restrict Z') :=
    isFiniteMeasure_restrict.2 hc.measure_lt_top.ne
  have hZ'm : MeasurableSet Z' := hc.isClosed.measurableSet
  have hbox : ∀ᵐ x ∂(volume.restrict Z'), ∀ j, |x j| ≤ a :=
    ae_restrict_of_forall_mem hZ'm hcoord
  -- Step 1: the size `η` of the perturbation
  have hβ'0 : 0 < β' := hα'.trans_le hα'β'
  set δ := Real.sqrt α' / Real.sqrt β' with hδ
  have hδ0 : 0 < δ := div_pos (Real.sqrt_pos.2 hα') (Real.sqrt_pos.2 hβ'0)
  have hlog : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  set η := min (1 / 4) (Real.log (1 + δ) / (8 * π * a)) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hlog (by positivity))
  have hη14 : η ≤ 1 / 4 := min_le_left _ _
  have hθ : (Real.exp (2 * π * a * η) ^ 2 - 1) * Real.sqrt β' < Real.sqrt α' := by
    have h1 : Real.exp (2 * π * a * η) ^ 2 = Real.exp (4 * π * a * η) := by
      rw [sq, ← Real.exp_add]; ring_nf
    have h2 : 4 * π * a * η ≤ Real.log (1 + δ) / 2 := by
      have : η ≤ Real.log (1 + δ) / (8 * π * a) := min_le_right _ _
      calc 4 * π * a * η ≤ 4 * π * a * (Real.log (1 + δ) / (8 * π * a)) := by gcongr
        _ = Real.log (1 + δ) / 2 := by field_simp; ring
    have h3 : Real.exp (4 * π * a * η) < 1 + δ := by
      calc Real.exp (4 * π * a * η) ≤ Real.exp (Real.log (1 + δ) / 2) := Real.exp_le_exp.2 h2
        _ < Real.exp (Real.log (1 + δ)) := Real.exp_lt_exp.2 (by linarith)
        _ = 1 + δ := Real.exp_log (by linarith)
    rw [h1]
    calc (Real.exp (4 * π * a * η) - 1) * Real.sqrt β' < δ * Real.sqrt β' :=
          mul_lt_mul_of_pos_right (by linarith) (Real.sqrt_pos.2 hβ'0)
      _ = Real.sqrt α' := by rw [hδ]; field_simp
  -- the perturbed family
  set ξ'' : ι' → E2 := fun i => ξ' i + (pushOff η (ξ' i 1) - ξ' i 1) • e2 with hξ''
  have hξ''1 : ∀ i, ξ'' i 1 = pushOff η (ξ' i 1) := fun i => by simp [hξ'']
  have hζ : ∀ i j, |ξ'' i j - ξ' i j| ≤ η := by
    intro i j
    fin_cases j
    · simp [hξ'', hη0.le]
    · simp only [Fin.mk_one, Fin.isValue, hξ''1]
      exact abs_pushOff_sub hη0.le _
  obtain ⟨hR'', -⟩ := isRieszFamily_perturb (μ := volume.restrict Z') (by linarith : (0 : ℝ) ≤ a)
    hη0.le hbox hR' hα' hα'β' hb' hθ ξ'' hζ
  have hLB'' : LocBessel ξ'' := hLB'.perturb hη0.le hζ
  obtain ⟨α'', β'', hα'', -, hb''⟩ := hR''.bounds
  have hsin : ∀ i, Real.sin (π * η) ≤ |Real.sin (π * ξ'' i 1)| := by
    intro i
    rw [hξ''1]
    exact le_abs_sin_pushOff hη0 (by linarith) _
  have hs₀ : 0 < Real.sin (π * η) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hsin0 : ∀ i, Real.sin (π * ξ'' i 1) ≠ 0 := fun i => abs_pos.1 (hs₀.trans_le (hsin i))
  -- Steps 2–5
  have ha' : ∀ z ∈ Z', |z 1| ≤ a := fun z hz => hcoord z hz 1
  have hcomp := isCompleteIn_thicken hc hcv hN1 hN2 ha' hR''.complete hsin0
  obtain ⟨α, hα, hlow⟩ := lower_thicken hc hN1 hα'' hb'' hLB'' hs₀ hsin
  have hLB : LocBessel (Sum.elim intVec ξ'') := locBessel_intVec.sum hLB''
  have hZc := isCompact_thicken hc
  obtain ⟨β, hβ0, hup⟩ := hLB (thicken Z') hZc.isClosed.measurableSet hZc.isBounded
  have hZfin : IsFiniteMeasure (volume.restrict (thicken Z')) :=
    isFiniteMeasure_restrict.2 hZc.measure_lt_top.ne
  have hcount : Countable ι' := hR'.countable
  refine ⟨(Fin 2 → ℤ) ⊕ ι', Sum.elim intVec ξ'', ⟨inferInstance, fun s => memLp_e _ _, hcomp,
    α, max α β, hα, le_max_left _ _, fun S c => ⟨hlow S c, (hup S c).trans ?_⟩⟩, hLB⟩
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sum_nonneg fun _ _ => sq_nonneg _)

end RieszBases
