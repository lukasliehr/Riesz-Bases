module

public import RieszBases.Sufficiency.Geometry.Chambers
public import RieszBases.Sufficiency.Geometry.Grid

@[expose] public section

/-!
# Local families of translated boxes (Lemma 6.1, Step 2)

Take a small box about each point in the facet orbit and reflect the
entire family. If the orbit already contains its reflection, cut the
prototype at zero along a fixed coordinate. The two reflected halves
then cover a neighborhood without overlapping interiors.
-/

open Filter Topology MeasureTheory Set Metric
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction

open Criterion

variable {d : ℕ} {P : Set (Space d)} {B : Normal P} {x : Space d}

structure Packet (B : Normal P) where
  R : Brick d
  T : Finset (Space d)
  stable : B.ClosedOn T R.carrier
  disjoint : ∀ t ∈ T, ∀ s ∈ T, t ≠ s →
    Disjoint (R.translate t).core (R.translate s).core
  reflected : ∀ t ∈ T, ∀ s ∈ T,
    Disjoint (R.translate t).core (-(R.translate s).core)

namespace Packet

variable (A : Packet B)

def region : Set (Space d) :=
  {z | ∃ t ∈ A.T, z ∈ (A.R.translate t).carrier ∨ -z ∈ (A.R.translate t).carrier}

theorem symm {z : Space d} (h : z ∈ A.region) : -z ∈ A.region := by
  obtain ⟨t,ht,he⟩ := h
  exact ⟨t,ht,by rw [neg_neg]; exact he.symm⟩

private theorem next_mem {t u z : Space d} (ht : t ∈ A.T)
    (hu : u ∈ B.D) (hz : z ∈ wall P u) (hm : z ∈ (A.R.translate t).carrier) :
    ∃ t' ∈ A.T, z + B.jump u ∈ (A.R.translate t').carrier := by
  rw [A.R.carrier_translate,mem_move] at hm
  have hh : z - t + t ∈ wall P u := by rwa [sub_add_cancel]
  refine ⟨_,A.stable _ ht _ hu _ hm hh,?_⟩
  rw [A.R.carrier_translate,mem_move,add_sub_add_right_eq_sub]
  exact hm

theorem jump_mem {u z : Space d} (hu : u ∈ B.D)
    (hz : z ∈ wall P u) (hm : z ∈ A.region) : z + B.jump u ∈ A.region := by
  obtain ⟨t,ht,h|h⟩ := hm
  · obtain ⟨s,hs,hh⟩ := A.next_mem ht hu hz h
    exact ⟨s,hs,Or.inl hh⟩
  · obtain ⟨s,hs,hh⟩ := A.next_mem ht (B.neg _ hu) (B.wall_neg hz) h
    rw [B.jump_neg hu,← neg_add] at hh
    exact ⟨s,hs,Or.inr hh⟩

private def halfBox (k : Fin d) (half : Prop) [Decidable half] (r : ℝ) (hr : 0 < r) :
    Brick d where
  lo i := if half ∧ i = k then 0 else -r
  hi _ := r
  lt i := by split <;> linarith

private theorem near_center (k : Fin d) (half : Prop) [Decidable half] (r : ℝ) (hr : 0 < r)
    {t z : Space d} (hz : z ∈ ((halfBox k half r hr).translate t).carrier) :
    Near r z t := by
  intro i
  have hh := hz i
  change t i + (if half ∧ i = k then 0 else -r) ≤ z i ∧ z i ≤ t i + r at hh
  rw [abs_le]
  split at hh <;> constructor <;> linarith

private theorem small_orbit (B : Normal P) (hx : x ∈ P) (T : Finset (Space d))
    (hT : ∀ t, t ∈ T ↔ t ∈ B.orbit x) :
    ∃ r : ℝ, 0 < r ∧
      (∀ t ∈ T, ∀ n ∈ B.D, ∀ z, Near r z t → z ∈ wall P n → t ∈ wall P n) ∧
      (∀ t ∈ T, ∀ s ∈ T, t ≠ s → ∀ z, Near r z t → Near r z s → False) ∧
      (∀ t ∈ T, ∀ s ∈ T, t ≠ -s → ∀ z, Near r z t → Near r z (-s) → False) := by
  have h1 : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t ∈ T, ∀ n ∈ B.D, ∀ z, Near r z t →
      z ∈ wall P n → t ∈ wall P n := by
    rw [eventually_all_finset]; intro t ht
    rw [eventually_all_finset]; intro n hn
    by_cases h : ⟪n,t⟫ = 1
    · exact Eventually.of_forall fun _ _ _ _ => ⟨B.orbit_subset hx ((hT t).mp ht),h⟩
    have hc : Continuous (fun z : Space d => ⟪n,z⟫) := continuous_const.inner continuous_id
    exact (eventually_near (x := t) (hc.continuousAt.eventually_ne h)).mono
      fun _ hh _ hz hw => (hh _ hz hw.2).elim
  have hsep (f : Space d → Space d) :
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t ∈ T, ∀ s ∈ T, t ≠ f s →
        ∀ z, Near r z t → Near r z (f s) → False := by
    rw [eventually_all_finset]; intro t _
    rw [eventually_all_finset]; intro s _
    by_cases ht : t = f s
    · exact Eventually.of_forall fun _ h => (h ht).elim
    exact (eventually_separate ht).mono fun _ hh _ => hh
  exact ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    (h1.and ((hsep id).and (hsep Neg.neg)))).exists

theorem around (B : Normal P) (k : Fin d) (hx : x ∈ P) :
    ∃ A : Packet B, A.region ∈ 𝓝 x := by
  classical
  let T := (B.finite_orbit hx).toFinset
  have hT (t) : t ∈ T ↔ t ∈ B.orbit x := (B.finite_orbit hx).mem_toFinset
  obtain ⟨r,hr,hface,hsep,hneg⟩ := small_orbit B hx T hT
  let half := -x ∈ T
  let R := halfBox k half r hr
  have hs : B.ClosedOn T R.carrier := by
    intro t ht n hn z hz hw
    have hh := (R.carrier_mem_move t z).mpr hz
    have h := hface _ ht _ hn _ (near_center k half r hr hh) hw
    exact (hT _).mpr (Normal.orbit_step ((hT _).mp ht)
      ⟨n,hn,_,B.jump_spec hn,h,rfl⟩)
  have hd : ∀ t ∈ T, ∀ s ∈ T, t ≠ s → Disjoint (R.translate t).core (R.translate s).core := by
    intro t ht s hs hne
    exact Set.disjoint_left.mpr fun z hz hz' => hsep _ ht _ hs hne _
      (near_center k half r hr ((R.translate t).sub hz))
      (near_center k half r hr ((R.translate s).sub hz'))
  have href : ∀ t ∈ T, ∀ s ∈ T, Disjoint (R.translate t).core (-(R.translate s).core) := by
    intro t ht s hs
    apply Set.disjoint_left.mpr
    intro z hz hn
    change -z ∈ (R.translate s).core at hn
    by_cases he : t = -s
    · have hnx : -x ∈ B.orbit x := by
        have h := Normal.orbit_neg ((hT _).mp hs)
        exact Normal.orbit_trans ((hT _).mp ht) (he.symm ▸ Normal.orbit_rev h)
      have hh : half := (hT _).mpr hnx
      have h1 := (hz k).1
      have h2 := (hn k).1
      simp only [Brick.translate,R,halfBox,hh,true_and,ite_true,add_zero,PiLp.neg_apply] at h1 h2
      rw [he,PiLp.neg_apply] at h1
      linarith
    have hnn := (near_center k half r hr ((R.translate s).sub hn)).neg
    rw [neg_neg] at hnn
    exact hneg _ ht _ hs he _ (near_center k half r hr ((R.translate t).sub hz)) hnn
  refine ⟨⟨R,T,hs,hd,href⟩,?_⟩
  refine mem_of_superset (Metric.ball_mem_nhds x hr) fun z hz => ?_
  have hh := near_of_dist_le (Metric.mem_ball.mp hz).le
  by_cases h : half ∧ z k < x k
  · refine ⟨-x,h.1,Or.inr ?_⟩
    intro i
    have hi := abs_le.mp (hh i)
    simp only [Brick.translate,R,halfBox,h.1,true_and,PiLp.neg_apply]
    by_cases he : i = k
    · subst i
      simp only [ite_true,add_zero]
      constructor <;> linarith [h.2]
    · rw [ite_eq_right he]; constructor <;> linarith
  · refine ⟨x,(hT _).mpr (B.orbit_self x),Or.inl ?_⟩
    intro i
    have hi := abs_le.mp (hh i)
    simp only [Brick.translate,R,halfBox]
    split
    next he =>
      obtain ⟨ha,rfl⟩ := he
      constructor <;> linarith [not_lt.mp (fun hlt => h ⟨ha,hlt⟩)]
    · constructor <;> linarith

theorem finite_cover (B : Normal P) (k : Fin d) :
    ∃ (n : ℕ) (A : Fin n → Packet B), ∀ x ∈ P, ∃ i, x ∈ (A i).region := by
  classical
  have hh : P ⊆ ⋃ A : Packet B, interior A.region := by
    intro x hx
    obtain ⟨A,hA⟩ := around B k hx
    exact Set.mem_iUnion.mpr ⟨A,mem_interior_iff_mem_nhds.mpr hA⟩
  obtain ⟨F,hF⟩ := B.compact.elim_finite_subcover _ (fun _ => isOpen_interior) hh
  let e := Fintype.equivFin F
  refine ⟨_,fun i => (e.symm i).val,fun x hx => ?_⟩
  obtain ⟨A,ha,hx⟩ := Set.mem_iUnion₂.mp (hF hx)
  exact ⟨e ⟨A,ha⟩,by simpa using interior_subset hx⟩

end Packet
end RieszBases.Construction
