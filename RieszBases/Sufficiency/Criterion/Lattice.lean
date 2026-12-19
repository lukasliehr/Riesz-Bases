module

public import RieszBases.Sufficiency.Criterion.Sampling

@[expose] public section

/-!
# Lattice fibres over the half-open cell
-/

open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace Pointwise

noncomputable section
namespace RieszBases.Criterion

variable {d N : ℕ}

theorem measurable_cube : MeasurableSet (cube N d) :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
    (MeasurableSet.univ_pi' (X := fun _ : Fin d => ℝ) fun _ => measurableSet_Ico)

theorem bounded_cube : Bornology.IsBounded (cube N d) :=
  isBounded_of_abs_coord_le (1 / (N : ℝ)) fun x hx i => by
    rw [abs_of_nonneg (hx i).1]
    exact (hx i).2.le

instance finite_volume_cube : IsFiniteMeasure (volume.restrict (cube N d)) :=
  isFiniteMeasure_restrict.mpr bounded_cube.measure_lt_top.ne

theorem cube_ae_cell : cube N d =ᵐ[volume] Folding.cell N d := by
  have he := Folding.boxIco_ae_eq_box (d := d) (fun _ => 0) (fun _ => 1 / (N : ℝ))
  exact he

theorem scaled_coord (hN : 0 < N) (m : Index d) (i : Fin d) :
    (N : ℝ) * scaled N m i = m i := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [scaled,intVec,mul_inv_cancel_left₀ hn]

theorem scaled_finite (hN : 0 < N) {S : Set (Space d)} (hS : Bornology.IsBounded S) :
    (scaled N ⁻¹' S).Finite := by
  obtain ⟨B,hB⟩ := hS.subset_closedBall 0
  obtain ⟨M,hM⟩ := exists_nat_ge ((N : ℝ) * B)
  refine (Set.finite_Icc (fun _ : Fin d => -(M : ℤ)) (fun _ => (M : ℤ))).subset ?_
  intro m hm
  have h := hB hm
  rw [Metric.mem_closedBall,dist_zero_right] at h
  have he (i : Fin d) : -(M : ℤ) ≤ m i ∧ m i ≤ (M : ℤ) := by
    have hh := (mul_le_mul_of_nonneg_left ((abs_coord_le_norm (scaled N m) i).trans h)
      (Nat.cast_nonneg (α := ℝ) N)).trans hM
    have hi : |(m i : ℝ)| ≤ M := by
      rw [← scaled_coord hN,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact hh
    exact_mod_cast abs_le.mp hi
  exact ⟨fun i => (he i).1,fun i => (he i).2⟩

theorem fibre_finite (hN : 0 < N) {S : Set (Space d)} (hS : Bornology.IsBounded S)
    (y : Space d) : (fibre N S y).Finite := by
  apply (scaled_finite hN (hS.sub (Bornology.isBounded_singleton (x := y)))).subset
  intro m hm
  exact ⟨_,hm,y,rfl,add_sub_cancel_left y _⟩

theorem fibres_finite (hN : 0 < N) {S : Set (Space d)} (hS : Bornology.IsBounded S) :
    (⋃ y ∈ cube N d, fibre N S y).Finite := by
  apply (scaled_finite hN (hS.sub bounded_cube)).subset
  intro m hm
  obtain ⟨y,hy,hm⟩ := Set.mem_iUnion₂.mp hm
  exact ⟨_,hm,y,hy,add_sub_cancel_left y _⟩

def address (N : ℕ) (x : Space d) : Index d := fun i => ⌊N * x i⌋
def reduce (N : ℕ) (x : Space d) := x - scaled N (address N x)

theorem reduce_mem (hN : 0 < N) (x : Space d) : reduce N x ∈ cube N d := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  intro i
  have he : N * reduce N x i = Int.fract (N * x i) := by
    rw [reduce, PiLp.sub_apply,mul_sub,scaled_coord hN]
    rfl
  exact ⟨(mul_nonneg_iff_of_pos_left hn).mp (he.symm ▸ Int.fract_nonneg _),
    (lt_div_iff₀' hn).mpr (he.trans_lt (Int.fract_lt_one _))⟩

theorem address_add (hN : 0 < N) {y : Space d} (hy : y ∈ cube N d) (m : Index d) :
    address N (y + scaled N m) = m := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  funext i
  have h₁ := mul_nonneg hn.le (hy i).1
  have h₂ := (lt_div_iff₀' hn).mp (hy i).2
  rw [address,PiLp.add_apply,mul_add,scaled_coord hN,Int.floor_add_intCast,
    Int.floor_eq_zero_iff.mpr ⟨h₁,h₂⟩,zero_add]

theorem reduce_add (hN : 0 < N) {y : Space d} (hy : y ∈ cube N d) (m : Index d) :
    reduce N (y + scaled N m) = y := by
  rw [reduce,address_add hN hy,add_sub_cancel_right]

theorem restore (N : ℕ) (x : Space d) : reduce N x + scaled N (address N x) = x :=
  sub_add_cancel _ _

theorem dual_period (hN : 0 < N) (n m : Index d) :
    e ((N : ℝ) • intVec n) (scaled N m) = 1 := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have he : ⟪intVec n,intVec m⟫_ℝ = ((∑ i, n i * m i : ℤ) : ℝ) := by
    simp [PiLp.inner_apply,intVec,mul_comm]
  rw [e,scaled,real_inner_smul_left,real_inner_smul_right,mul_inv_cancel_left₀ hn,he,
    Complex.ofReal_intCast,mul_comm _ (↑(∑ i, n i * m i : ℤ) : ℂ),
    Complex.exp_int_mul_two_pi_mul_I]

end RieszBases.Criterion
