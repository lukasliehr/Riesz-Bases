module

public import RieszBases.Necessity.Cutoff.StationaryForm

@[expose] public section

/-!
# Compression of the invariant limit form

A finite trigonometric multiplier can be moved through the limiting
sesquilinear form by invariance. The same holds for a spectral projection
by the scalar grid limit. Positivity gives the compression inequality.
-/

open Filter Topology MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Cutoff.Test

variable {H J A X K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace A] [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {p : CircleCut.Pairing X K} {ι : X →ₗ[ℂ] H} {d : Model H J A} (q : Test p ι d)

def Moves (x y : H) (f : ℝ → ℂ) : Prop :=
  ∃ z w, d.Acts x z f ∧ d.Acts y w (fun t => conj (f t)) ∧ q.B z y = q.B x w

variable {q} {x y : H} {f g : ℝ → ℂ}

theorem Moves.zero : q.Moves x y (fun _ => 0) := by
  refine ⟨0, 0, Model.Acts.zero _, (Model.Acts.zero _).congr (by simp), ?_⟩
  have hl := q.B_smul_left 0 x y
  have hr := q.B_smul_right 0 x y
  simp at hl hr
  exact hl.trans hr.symm

theorem Moves.sub (hf : q.Moves x y f) (hg : q.Moves x y g) :
    q.Moves x y (fun b => f b - g b) := by
  obtain ⟨z, w, hz, hw, h⟩ := hf
  obtain ⟨z', w', hz', hw', h'⟩ := hg
  exact ⟨z-z', w-w', hz.sub hz', (hw.sub hw').congr (by simp), by
    rw [B_sub_left, B_sub_right, h, h']⟩

theorem Moves.mul (c : ℂ) (hf : q.Moves x y f) :
    q.Moves x y (fun b => c * f b) := by
  obtain ⟨z, w, hz, hw, h⟩ := hf
  exact ⟨c • z, conj c • w, hz.smul _, (hw.smul _).congr (by simp), by
    rw [B_smul_left, B_smul_right, h]⟩

theorem Moves.sum {I : Type*} (s : Finset I) {v : I → ℝ → ℂ}
    (h : ∀ i ∈ s, q.Moves x y (v i)) : q.Moves x y (fun b => ∑ i ∈ s, v i b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Moves.zero (q := q) (x := x) (y := y))
  | @insert a s ha ih =>
    simp_rw [sum_insert ha]
    simpa using (h a (mem_insert_self _ _)).sub
      ((ih fun i hi => h i (mem_insert_of_mem hi)).mul (-1))

theorem Moves.tendsto {f : ℕ → ℝ → ℂ} {g : ℝ → ℂ} {z w : H}
    (hf : ∀ n, q.Moves x y (f n)) (hb : ∀ n b, ‖f n b‖ ≤ 1) (hg : ∀ b, ‖g b‖ ≤ 1)
    (ht : ∀ b, Tendsto (fun n => f n b) atTop (𝓝 (g b))) (hz : d.Acts x z g)
    (hw : d.Acts y w (fun t => conj (g t))) : q.B z y = q.B x w := by
  choose v u hv hu he using hf
  apply tendsto_nhds_unique (q.B_tendsto_left (Model.Acts.tendsto hv hz zero_le_one hb hg ht) y)
  refine (q.B_tendsto_right x (Model.Acts.tendsto hu hw zero_le_one ?_ ?_ ?_)).congr
    fun n => (he n).symm
  · intro n b; simpa using hb n b
  · intro b; simpa using hg b
  · intro b; exact (continuous_star.tendsto _).comp (ht b)


variable (q) (o : Orbit p ι d) {M N : ℝ}

include o

theorem moves_phase (hx : x ∈ ball p ι M) (hy : y ∈ ball p ι N) (s : ℝ) :
    q.Moves x y (fun b => phase (s*b)) := by
  refine ⟨d.flow s x, d.flow (-s) y, d.flow_acts _ _, (d.flow_acts _ _).congr ?_, ?_⟩
  · intro b; rw [neg_mul, phase_neg]
  simpa only [← Model.flow_add, add_neg_cancel, Model.flow_zero] using
    q.B_invariant s hx (o.flow_ball (-s) hy)

theorem moves_dir (hx : x ∈ ball p ι M) (hy : y ∈ ball p ι N)
    (m : ℕ) (s c : ℝ) :
    q.Moves x y (fun b => ((‖dir m (s*b+c)‖^2:ℝ):ℂ)) := by
  simp_rw [dir_sq, mul_add, add_comm (_ * _) (_ * c), phase_add]
  refine Moves.sum _ (v := fun (i : ℕ) b => ∑ j ∈ range m, phase ((i-(j:ℝ))*c) *
    phase ((i-(j:ℝ))*(s*b))) ?_
  intro i _
  refine Moves.sum _ (v := fun (j : ℕ) b => phase ((i-(j:ℝ))*c) * phase ((i-(j:ℝ))*(s*b))) ?_
  intro j _
  simp_rw [← mul_assoc]
  exact (q.moves_phase o hx hy ((i-(j:ℝ))*s)).mul _

theorem moves_trunc (hx : x ∈ ball p ι M) (hy : y ∈ ball p ι N)
    (m : ℕ) (s a : ℝ) : q.Moves x y (fun b => trunc m (s*(b-a))) := by
  simp only [trunc, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul,
    div_eq_inv_mul]
  apply Moves.mul
  refine Moves.sum _ (v := fun k b => (weight m k:ℂ) *
    ((‖dir (8*m) (gap m k (s*(b-a)))‖^2 : ℝ):ℂ)) ?_
  intro k _
  have he (b : ℝ) : gap m k (s*(b-a)) =
      s*b + (-(s*a) - (k - 4*(m:ℝ))/↑(8*m:ℕ)) := by unfold gap; ring
  simp_rw [he]
  exact (q.moves_dir o hx hy _ _ _).mul _

theorem move_Ici (hx : x ∈ ball p ι M) (hy : y ∈ ball p ι N) (a : ℝ) :
    q.B (d.proj (measurableSet_Ici (a := a)) x) y =
      q.B x (d.proj (measurableSet_Ici (a := a)) y) := by
  refine Moves.tendsto (fun n => q.moves_trunc o hx hy (gridSize n) (↑(n+1:ℕ):ℝ)⁻¹ a)
    ?_ (norm_indicator_one_le _) ?_ (d.proj_acts _ _) ((d.proj_acts _ _).congr ?_)
  · intro n t
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (trunc_mem (gridSize_pos n) _).1]
    exact (trunc_mem (gridSize_pos n) _).2
  · intro b
    simpa [inv_mul_eq_div, Function.comp_def, Set.indicator, apply_ite Complex.ofReal,
      sub_nonneg] using (Complex.continuous_ofReal.tendsto _).comp (trunc_limit (b-a))
  · intro t; exact (conj_indicator_one _ _).symm

theorem move_Ioi (hx : x ∈ ball p ι M) (hy : y ∈ ball p ι N) (a : ℝ) :
    q.B (d.proj (measurableSet_Ioi (a := a)) x) y =
      q.B x (d.proj (measurableSet_Ioi (a := a)) y) := by
  have he (u : H) : Tendsto (fun n : ℕ => d.proj (measurableSet_Ici (a := a + 1/(n+1:ℝ))) u)
      atTop (𝓝 (d.proj (measurableSet_Ioi (a := a)) u)) := by
    refine Model.Acts.tendsto (fun _ => d.proj_acts _ _) (d.proj_acts _ _)
      zero_le_one (fun _ => norm_indicator_one_le _) (norm_indicator_one_le _) ?_
    intro b
    apply tendsto_const_nhds.congr'
    by_cases hab : a < b
    · have hlim : Tendsto (fun n : ℕ => a + 1/(n+1:ℝ)) atTop (𝓝 a) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add a
      filter_upwards [hlim.eventually (gt_mem_nhds hab)] with n hn
      simp only [Set.indicator, Set.mem_Ioi, Set.mem_Ici, ite_eq_left hn.le, ite_eq_left hab]
    filter_upwards with n
    have hh : ¬ a + 1/(n+1:ℝ) ≤ b := by linarith [show 0 < 1 / (n+1:ℝ) by positivity]
    simp only [Set.indicator, Set.mem_Ioi, Set.mem_Ici, ite_eq_right hh, ite_eq_right hab]
  exact tendsto_nhds_unique ((q.B_tendsto_left (he x) y).congr fun _ =>
    q.move_Ici o hx hy _) (q.B_tendsto_right x (he y))


omit o in
theorem compress {S : Set ℝ} (h : MeasurableSet S)
    (hx : x ∈ ball p ι M) (hz : d.proj h x ∈ ball p ι N)
    (hm : ∀ {u v : H} {U V : ℝ}, u ∈ ball p ι U → v ∈ ball p ι V →
      q.B (d.proj h u) v = q.B u (d.proj h v)) :
    (q.B (d.proj h x) (d.proj h x)).re ≤ (q.B x x).re := by
  have he := hm hx hz
  have he' := hm hz hx
  rw [d.proj_idem] at he he'
  have hn := q.B_nonneg (x - d.proj h x)
  rw [B_sub_left, B_sub_right, B_sub_right, ← he, he'] at hn
  simp only [sub_self, sub_zero, Complex.sub_re] at hn
  linarith

omit o in
theorem proj_Ico {a b : ℝ} (h : a ≤ b) (x : H) :
    d.proj (measurableSet_Ico (a := a) (b := b)) x =
      d.proj (measurableSet_Ici (a := a)) x - d.proj (measurableSet_Ici (a := b)) x := by
  refine Model.Acts.unique (d.proj_acts _ _) (((d.proj_acts _ _).sub
    (d.proj_acts _ _)).congr ?_)
  intro t
  simp only [Set.indicator, Set.mem_Ici, Set.mem_Ico, Pi.one_apply]
  split_ifs <;> simp_all <;> grind

omit o in
theorem proj_singleton (a : ℝ) (x : H) :
    d.proj (measurableSet_singleton a) x =
      d.proj (measurableSet_Ici (a := a)) x - d.proj (measurableSet_Ioi (a := a)) x := by
  refine Model.Acts.unique (d.proj_acts _ _) (((d.proj_acts _ _).sub
    (d.proj_acts _ _)).congr ?_)
  intro t
  rcases lt_trichotomy t a with h | h | h
  · simp [h.not_ge, h.not_gt, h.ne]
  · simp [h]
  · simp [h, h.le, h.ne']

theorem compress_Ico (hx : x ∈ ball p ι M) {a b : ℝ} (h : a ≤ b) :
    let z := d.proj (measurableSet_Ico (a := a) (b := b)) x
    (q.B z z).re ≤ (q.B x x).re := by
  refine q.compress _ hx (o.cutoff_Ico h x hx) ?_
  intro u v U V hu hv
  rw [proj_Ico h, proj_Ico h, B_sub_left, B_sub_right, q.move_Ici o hu hv, q.move_Ici o hu hv]

theorem compress_singleton (hx : x ∈ ball p ι M) (a : ℝ) :
    let z := d.proj (measurableSet_singleton a) x
    (q.B z z).re ≤ (q.B x x).re := by
  refine q.compress _ hx (o.cutoff_singleton a x hx) ?_
  intro u v U V hu hv
  rw [proj_singleton, proj_singleton, B_sub_left, B_sub_right, q.move_Ici o hu hv,
    q.move_Ioi o hu hv]

end RieszBases.Cutoff.Test
