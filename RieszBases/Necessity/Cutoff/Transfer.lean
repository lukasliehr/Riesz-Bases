module

public import RieszBases.Necessity.Cutoff.Model
public import RieszBases.Necessity.Cutoff.Sampling
public import RieszBases.Necessity.Cutoff.Multiplier

@[expose] public section

/-!
# Transference to spectral half-spaces

Apply the discrete circle estimate to the points of one orbit. Their
demodulated positive part converges in the Hilbert norm to the projection
onto nonnegative spectrum. We can therefore work with closed gauge balls.
-/

open Filter Topology MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace RieszBases.Cutoff

open CircleCut

variable {H J A X K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [MeasurableSpace A] [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

def ball (p : Pairing X K) (ι : X →ₗ[ℂ] H) (a : ℝ) : Set H :=
  closure (ι '' {x | gauge p x ≤ a})

theorem ball_mono {p : Pairing X K} {ι : X →ₗ[ℂ] H} {a b : ℝ} (h : a ≤ b) :
    ball p ι a ⊆ ball p ι b :=
  closure_mono (Set.image_mono fun _ hx => le_trans hx h)

theorem ball_sub {p : Pairing X K} {ι : X →ₗ[ℂ] H} {a b : ℝ} {x y : H}
    (hx : x ∈ ball p ι a) (hy : y ∈ ball p ι b) : x - y ∈ ball p ι (a+b) := by
  refine map_mem_closure₂ continuous_sub hx hy ?_
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  refine ⟨u - v, ?_, map_sub _ _ _⟩
  have hn : gauge p (-v) = gauge p v := by simpa using gauge_smul p (-1) v
  rw [Set.mem_ofPred, sub_eq_add_neg]
  exact (gauge_add _ _ _).trans (add_le_add hu (hn.le.trans hv))

structure Orbit (p : Pairing X K) (ι : X →ₗ[ℂ] H) (d : Model H J A) where
  T : ℝ → X →ₗ[ℂ] X
  bound : ∀ s x, gauge p (T s x) ≤ gauge p x
  diag : ∀ s x, d.Acts (ι x) (ι (T s x)) (fun b => phase (s*b))

namespace Orbit

variable {p : Pairing X K} {ι : X →ₗ[ℂ] H} {d : Model H J A} (o : Orbit p ι d)

def sample (t : ℝ) (x : X) (i : ℕ) := o.T (i*t) x

def transfer (N : ℕ) (t : ℝ) (x : X) : X :=
  recover N (fun i => o.T (-(i*t))) (o.sample t x)

theorem gauge_transfer {N : ℕ} (hN : 0 < N) (t : ℝ) (x : X) :
    gauge p (o.transfer N t x) ≤ 4 * gauge p x :=
  gauge_recover p hN _ _ (fun _ _ => o.bound _ _) (gauge_nonneg _ _) fun _ => o.bound _ _


theorem coeff_acts (N k : ℕ) (t : ℝ) (x : X) :
    d.Acts (ι x) (ι (coeff N k (o.sample t x)))
      (fun b => win N k / (↑(8*N:ℕ) : ℂ) * dir (8*N) (gap N k (t*b))) := by
  rw [coeff, map_smul, map_sum]
  refine Model.Acts.smul _ (Model.Acts.sum (F := fun (i : ℕ) b =>
    phase (i * gap N k (t*b))) _ ?_)
  intro i _
  rw [map_smul]
  refine ((o.diag (i*t) x).smul _).congr ?_
  intro b
  rw [wave, ← phase_neg, ← phase_add, gap, freq]
  push_cast
  congr 1
  ring

theorem plus_acts (N i : ℕ) (t : ℝ) (x : X) :
    d.Acts (ι x) (ι (plus N (o.sample t x) i)) (fun b =>
      ∑ k ∈ range (8*N), wave (8*N) (freq N k) i *
        (weight N k / (↑(8*N:ℕ) : ℂ) * dir (8*N) (gap N k (t*b)))) := by
  rw [plus, map_sum]
  refine Model.Acts.sum (F := fun k b => wave (8*N) (freq N k) i *
    (weight N k / (↑(8*N:ℕ) : ℂ) * dir (8*N) (gap N k (t*b)))) _ ?_
  intro k _
  by_cases hk : 4*N ≤ k
  · simp only [ite_eq_left hk, map_smul, weight]
    exact (o.coeff_acts N k t x).smul _
  · simp only [ite_eq_right hk, weight, map_zero, Complex.ofReal_zero, zero_div, zero_mul,
      mul_zero]
    exact Model.Acts.zero _

theorem transfer_acts (N : ℕ) (t : ℝ) (x : X) :
    d.Acts (ι x) (ι (o.transfer N t x)) (fun b => trunc N (t*b)) := by
  rw [transfer, recover, map_smul, map_sum]
  refine (Model.Acts.smul _ (Model.Acts.sum (range (8*N)) (fun (i : ℕ) _ =>
    (o.diag (-(i*t)) _).mul (o.plus_acts N i t x)))).congr ?_
  intro b
  simp only [trunc, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_natCast, mul_sum, Finset.sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  let m := 8*N
  let D := dir m (gap N k (t*b))
  have he (i : ℕ) : phase (-(i*t)*b) * wave m (freq N k) i =
      conj (phase (i * gap N k (t*b))) := by
    rw [wave, ← phase_add, ← phase_neg, gap, freq]
    unfold m
    push_cast
    congr 1
    ring
  have hh (i : ℕ) : (m:ℂ)⁻¹ * (phase (-(i*t)*b) *
      (wave m (freq N k) i * ((weight N k / (m:ℂ)) * D))) =
      ((weight N k:ℂ) * D / (m:ℂ)^2) * conj (phase (i * gap N k (t*b))) := by
    rw [← he]
    ring
  change ∑ i ∈ range m, (m:ℂ)⁻¹ * (phase (-(i*t)*b) *
      (wave m (freq N k) i * ((weight N k / (m:ℂ)) * D))) =
      (weight N k:ℂ) * (‖D‖:ℂ)^2 / (m:ℂ)^2
  simp_rw [hh]
  rw [← mul_sum, ← map_sum]
  change ((weight N k:ℂ) * D / (m:ℂ)^2) * conj D =
    (weight N k:ℂ) * (‖D‖:ℂ)^2 / (m:ℂ)^2
  rw [← Complex.ofReal_pow, Complex.sq_norm, ← Complex.mul_conj]
  ring


def approx (n : ℕ) (x : X) := o.transfer (gridSize n) (↑(n+1:ℕ) : ℝ)⁻¹ x

theorem tendsto_approx (x : X) :
    Tendsto (fun n => ι (o.approx n x)) atTop
      (𝓝 (d.proj (measurableSet_Ici (a := 0)) (ι x))) := by
  refine Model.Acts.tendsto (fun n => o.transfer_acts (gridSize n) (↑(n+1:ℕ):ℝ)⁻¹ x)
    (d.proj_acts _ _) zero_le_one ?_ (norm_indicator_one_le _) ?_
  · intro n t
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (trunc_mem (gridSize_pos n) _).1]
    exact (trunc_mem (gridSize_pos n) _).2
  intro b
  simpa [Function.comp_def, inv_mul_eq_div, Set.indicator, apply_ite Complex.ofReal] using
    (Complex.continuous_ofReal.tendsto _).comp (trunc_limit b)

include o in
theorem cutoff (x : H) {a : ℝ} (hx : x ∈ ball p ι a) :
    d.proj (measurableSet_Ici (a := 0)) x ∈ ball p ι (4*a) := by
  refine (isClosed_closure.preimage (d.proj (measurableSet_Ici (a := 0))).continuous
    |>.closure_subset_iff.mpr ?_) hx
  rintro _ ⟨y, hy, rfl⟩
  refine mem_closure_of_tendsto (o.tendsto_approx y) (Eventually.of_forall fun n => ?_)
  exact ⟨o.approx n y, (o.gauge_transfer (gridSize_pos n) _ y).trans
    (mul_le_mul_of_nonneg_left hy (by norm_num)), rfl⟩


end Orbit

variable {p : Pairing X K} {ι : X →ₗ[ℂ] H} {d : Model H J A} (o : Orbit p ι d)

def Model.translate (d : Model H J A) (a : ℝ) : Model H J A :=
  { d with b := fun j y => d.b j y - a, meas := fun j => (d.meas j).sub_const a }

def Orbit.translate (a : ℝ) : Orbit p ι (d.translate a) where
  T s := phase (-(s*a)) • o.T s
  bound := by
    intro s x
    rw [LinearMap.smul_apply, gauge_smul, phase_norm, one_mul]
    exact o.bound s x
  diag := by
    intro s x j
    rw [LinearMap.smul_apply, map_smul]
    have h := (o.diag s x).smul (phase (-(s*a))) j
    refine h.trans (Eventually.of_forall fun y => ?_)
    change phase (-(s*a)) * phase (s * d.b j y) * _ =
      phase (s * (d.b j y - a)) * (d.V (ι x) j) y
    rw [← phase_add, mul_sub, sub_eq_neg_add]

include o

theorem Orbit.cutoff_Ici (a : ℝ) (x : H) {M : ℝ} (hx : x ∈ ball p ι M) :
    d.proj (measurableSet_Ici (a := a)) x ∈ ball p ι (4*M) := by
  have he : (d.translate a).proj (measurableSet_Ici (a := 0)) x =
      d.proj (measurableSet_Ici (a := a)) x := by
    apply Model.Acts.unique _ (d.proj_acts _ _)
    intro j
    refine ((d.translate a).proj_acts _ x j).trans (Eventually.of_forall fun y => ?_)
    simp [Model.translate, Set.indicator, sub_nonneg]
    rfl
  rw [← he]
  exact (o.translate a).cutoff x hx

theorem Orbit.cutoff_Ico {a b : ℝ} (hab : a ≤ b) (x : H) {M : ℝ} (hx : x ∈ ball p ι M) :
    d.proj (measurableSet_Ico (a := a) (b := b)) x ∈ ball p ι (8*M) := by
  have he := (d.proj_acts (measurableSet_Ici (a := a)) x).sub
    (d.proj_acts (measurableSet_Ici (a := b)) x)
  rw [Model.Acts.unique (d.proj_acts _ _) (he.congr (g := (Set.Ico a b).indicator 1) ?_),
    show (8:ℝ)*M = 4*M + 4*M by ring]
  · exact ball_sub (o.cutoff_Ici a x hx) (o.cutoff_Ici b x hx)
  intro t
  simp only [Set.indicator, Set.mem_Ici, Set.mem_Ico, Pi.one_apply]
  split_ifs <;> simp_all <;> grind
