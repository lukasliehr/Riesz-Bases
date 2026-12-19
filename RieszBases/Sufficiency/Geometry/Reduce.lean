module

public import RieszBases.Sufficiency.Geometry.Windows
public import RieszBases.Sufficiency.Criterion.Result

@[expose] public section

/-!
# Reduction to admissible steps for normalized polytopes

In the absence of oblique constraints the polytope is a cube.
Otherwise choose an arbitrarily small reciprocal integer a. The
geometric construction may pass to any multiple of its denominator,
which makes 1-a a lattice height.
-/

open Filter Topology Set Module
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction

open Criterion Relations

variable {N d : ℕ} {a r η : ℝ} {P : Set (Space d)} {B : Normal P}

theorem cube0_bounded (d : ℕ) (a : ℝ) : Bornology.IsBounded (cube0 d a) :=
  isBounded_of_abs_coord_le a fun _ hx => hx

theorem Normal.cube (B : Normal P) (h : ¬∃ n ∈ B.D, Oblique n) : P = cube0 d 1 := by
  refine Set.Subset.antisymm (fun _ hx => B.outer hx) ?_
  intro x hx
  refine (B.mem x).mpr fun n hn => ?_
  have hno : ¬Oblique n := fun he => h ⟨n,hn,he⟩
  unfold Oblique at hno
  obtain ⟨i,hi⟩ := not_forall.mp hno
  rcases not_and_or.mp hi with h₁ | h₂
  · rw [not_not.mp h₁,dir_inner]; exact (abs_le.mp (hx i)).2
  · rw [not_not.mp h₂,inner_neg_left,dir_inner]; linarith [(abs_le.mp (hx i)).1]

theorem admits_cube0 (d : ℕ) : AdmitsRieszBasisOfExponentials (cube0 d 1) := by
  simpa only [cube0,abs_le] using
    admits_box (d := d) (fun _ => -1) (fun _ => 1) (fun _ => by norm_num)

/-- A family of geometric steps must work for all arbitrarily fine
reciprocal choices of a and one suitable multiple N of its denominator.
The mesh is selected before the frequency patch is constructed. -/
def Programs (B : Normal P) (C : Centers B η) : Prop :=
  ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ k : ℕ, 0 < k →
    ∃ N : ℕ, 0 < N ∧ k ∣ N ∧ ∀ H : Patch N P (cube0 d a) (C.enlarged a),
      ∃ (J : ℕ) (R : Steps d J), R.Admissible H ∧ R.RectangularHeight N P (cube0 d a)

theorem choose_scale (hr : 0 < r) (hη : 0 < η) (hη' : η < 1)
    {p : ℝ → Prop} (hp : ∀ᶠ x in 𝓝[>] (0:ℝ), p x) :
    ∃ (a : ℝ) (k : ℕ), p a ∧ 0 < k ∧ ∀ N : ℕ, 0 < N → k ∣ N → Scale N r η a := by
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht' : Tendsto (fun n : ℕ => 1 / ((n : ℝ)+1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall fun _ => by
      change 0 < 1 / (_ + 1 : ℝ)
      positivity⟩
  obtain ⟨n,hpn,hle⟩ := ((ht'.eventually hp).and
    (ht.eventually (gt_mem_nhds (show (0:ℝ) < η*r/20 by positivity)))).exists
  refine ⟨_,n+1,hpn,Nat.succ_pos _,fun N hn hk => ?_⟩
  have h1 : (n : ℝ)+1 ≤ N := by exact_mod_cast Nat.le_of_dvd hn hk
  refine ⟨hn,hη,hη',by positivity,by linarith,?_,?_⟩
  · rw [one_div]
    exact inv_anti₀ (by positivity) h1
  · obtain ⟨m,hm⟩ := hk
    refine ⟨m,?_⟩
    rw [hm,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Int.cast_natCast,one_div,mul_comm _ (m : ℝ),
      mul_assoc,mul_inv_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0),mul_one]

/-- The geometric construction of §§5–6 implies full sufficiency via
the checked analytic criterion of §4. -/
theorem sufficiency_of_programs (hd : 3 ≤ d) (hp : IsPolytope P) (hi : (interior P).Nonempty)
    (hs : IsCentrallySymmetric P) (hf : ∀ F, IsFacet P F → IsCentrallySymmetric F)
    (geom : ∀ Q : Set (Space d), ∀ B : Normal Q, (∃ n ∈ B.D, Oblique n) →
      ∀ {η : ℝ}, ∀ C : Centers B η, Programs B C) :
    AdmitsRieszBasisOfExponentials P := by
  apply admits_of_normal hp hi hs hf
  intro Q B
  by_cases ho : ∃ n ∈ B.D, Oblique n
  · obtain ⟨r,hB⟩ := B.body
    obtain ⟨η,⟨C⟩⟩ := B.centers
    obtain ⟨a,k,hprog,hk,hscale⟩ := choose_scale hB.pos C.pos
      (show η < 1 by linarith [C.small]) (geom Q B ho C)
    obtain ⟨N,hN,hdiv,hsteps⟩ := hprog k hk
    have sc := hscale N hN hdiv
    obtain ⟨H⟩ := C.patch hd hB sc
    obtain ⟨J,R,hadm,hheight⟩ := hsteps H
    have ha : ∀ x : Space d, x ∈ cube0 d a ↔ -x ∈ cube0 d a :=
      fun x => ⟨cube0_neg,fun h => by simpa using cube0_neg h⟩
    exact (Stage.mk H R hN B.compact (cube0_bounded d a) ha
      (C.subset_enlarged sc.apos.le) hadm hheight).admits
  · rw [B.cube ho]
    exact admits_cube0 d

end RieszBases.Construction
