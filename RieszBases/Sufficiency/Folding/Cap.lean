module

public import RieszBases.Sufficiency.Folding.Count
public import RieszBases.Sufficiency.Nazarov

@[expose] public section

/-!
# Strict decrease by the endpoint moment bound

A projected unit circle point has at most two inverse images. Thus
three strict crossings of a horizontal level are impossible. Depending
on membership of the origin, the cap or its complement is a linear
interval. The signed sum of the jumps over any such interval has
absolute value at most one.
-/
open Set Finset

noncomputable section
namespace RieszBases.Folding

private theorem unit_pair {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (he : a.re = b.re) (hn : a ≠ b) : a.im = - b.im := by
  have h₁ : Complex.normSq a = 1 := by rw [Complex.normSq_eq_norm_sq, ha, one_pow]
  have h₂ : Complex.normSq b = 1 := by rw [Complex.normSq_eq_norm_sq, hb, one_pow]
  rw [Complex.normSq_apply, he] at h₁
  rw [Complex.normSq_apply] at h₂
  have hm : (a.im - b.im) * (a.im + b.im) = 0 := by nlinarith
  exact eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.mp hm).resolve_left (fun h => hn (Complex.ext he (sub_eq_zero.mp h))))

private theorem no_triple {u : ℂ} (hu : ‖u‖ = 1) {x y z : ℝ} (hx : 0 ≤ x)
    (hxy : x < y) (hyz : y < z) (hz : z < 1)
    (he : (u * osc x).re = (u * osc y).re)
    (he' : (u * osc y).re = (u * osc z).re) : False := by
  have hn := norm_ne_zero_iff.mp (by rw [hu]; norm_num : ‖u‖ ≠ 0)
  have h (t) : ‖u * osc t‖ = 1 := by rw [norm_mul, hu, osc_norm, mul_one]
  have hne (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) :
      u * osc a ≠ u * osc b := fun he => hab.ne
    (osc_injOn ⟨ha,hab.trans hb⟩ ⟨ha.trans hab.le,hb⟩ (mul_left_cancel₀ hn he))
  have h₁ := unit_pair (h x) (h y) he (hne x y hx hxy (hyz.trans hz))
  have h₂ := unit_pair (h y) (h z) he' (hne y z (hx.trans hxy.le) hyz hz)
  exact hne _ _ hx (hxy.trans hyz) hz (Complex.ext (he.trans he') (by rw [h₁,h₂,neg_neg]))

private theorem no_alternation {u : ℂ} (hu : ‖u‖ = 1) {a b c : U} (hab : a ≤ b)
    (hbc : b ≤ c) {t : ℝ} (h0 : (u * osc 0).re < t)
    (ha : t < (u * osc a.val).re) (hb : (u * osc b.val).re < t)
    (hc : t < (u * osc c.val).re) : False := by
  let f := fun x => (u * osc x).re
  have hf : Continuous f := by unfold f osc; fun_prop
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Ioo a.property.1 hf.continuousOn ⟨h0,ha⟩
  obtain ⟨y,hy,hy'⟩ :=
    intermediate_value_Ioo' (show a.val ≤ b.val from hab) hf.continuousOn ⟨hb,ha⟩
  obtain ⟨z,hz,hz'⟩ :=
    intermediate_value_Ioo (show b.val ≤ c.val from hbc) hf.continuousOn ⟨hb,hc⟩
  exact no_triple hu hx.1.le (hx.2.trans hy.1) (hy.2.trans hz.1) (hz.2.trans c.property.2)
    (hx'.trans hy'.symm) (hy'.trans hz'.symm)

def IntervalPred (P : U → Prop) : Prop :=
  ∀ a b c, a ≤ b → b ≤ c → P a → P c → P b

theorem cap_interval (u : ℂ) (hu : ‖u‖ = 1) (t : ℝ) :
    IntervalPred (fun p => t ≤ (u * osc p.val).re) ∨
      IntervalPred (fun p => ¬t ≤ (u * osc p.val).re) := by
  by_cases h : (u * osc 0).re < t
  · left
    intro a b c hab hbc ha hc
    by_contra! hb
    obtain ⟨s,hs,hs'⟩ := exists_between (max_lt h hb)
    exact no_alternation hu hab hbc ((le_max_left _ _).trans_lt hs)
      (hs'.trans_le ha) ((le_max_right _ _).trans_lt hs) (hs'.trans_le hc)
  · right
    intro a b c hab hbc ha hc hb
    obtain ⟨s,hs,hs'⟩ := exists_between (max_lt (not_le.mp ha) (not_le.mp hc))
    have h' := (le_max_left _ _).trans_lt hs
    have h'' := (le_max_right _ _).trans_lt hs
    apply no_alternation (u := -u) (by rwa [norm_neg]) hab hbc (t := -s)
    all_goals simp only [neg_mul, Complex.neg_re, neg_lt_neg_iff]; linarith


variable {S : Set U}

/-- The offset immediately before the cut at zero is still a binary value. -/
theorem Jumps.offset (h : Jumps S) : 0 ≤ h.b ∧ h.b ≤ 1 := by
  obtain ⟨t,ht⟩ : ∃ t, cuts h.pts t = h.pts := by
    rcases h.pts.eq_empty_or_nonempty with he | he
    · exact ⟨⟨0,le_rfl,zero_lt_one⟩,by simp [he,cuts]⟩
    · exact ⟨h.pts.max' he, Finset.filter_eq_self.mpr fun _ hp => Finset.le_max' _ _ hp⟩
  have he := h.eval t
  rw [ht, h.total, add_zero] at he
  rw [← he]
  exact bit_bounds _

theorem Jumps.interval_sum (h : Jumps S) {P : U → Prop} [DecidablePred P]
    (hp : IntervalPred P) :
    |∑ p ∈ h.pts.filter P, h.c p| ≤ 1 := by
  let r := h.pts.filter P
  rcases r.eq_empty_or_nonempty with hr | hr
  · change |∑ p ∈ r, h.c p| ≤ 1
    simp [hr]
  let a := r.min' hr
  let b := r.max' hr
  have ha := Finset.mem_filter.mp (r.min'_mem hr)
  have hb := Finset.mem_filter.mp (r.max'_mem hr)
  have hab : a ≤ b := r.min'_le _ (r.max'_mem hr)
  have hleft : 0 ≤ h.b + ∑ p ∈ before h.pts a, h.c p ∧
      h.b + ∑ p ∈ before h.pts a, h.c p ≤ 1 := by
    rcases (before h.pts a).eq_empty_or_nonempty with he | he
    · simpa [he] using h.offset
    · let c := (before h.pts a).max' he
      have hc : c < a := (Finset.mem_filter.mp (Finset.max'_mem _ he)).2
      have e : before h.pts a = cuts h.pts c := by
        ext p
        exact ⟨fun h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,
          Finset.le_max' _ _ h⟩,fun h => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.trans_lt hc⟩⟩
      rw [e, ← h.eval]
      exact bit_bounds _
  have eq : h.pts.filter P = (cuts h.pts b).filter (fun p => ¬ p < a) := by
    ext p
    refine ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp h).1, r.le_max' _ h⟩, not_lt.mpr (r.min'_le _ h)⟩,fun h => ?_⟩
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp h
    obtain ⟨h₃,h₄⟩ := Finset.mem_filter.mp h₁
    exact Finset.mem_filter.mpr ⟨h₃,hp a p b (not_lt.mp h₂) h₄ ha.2 hb.2⟩
  have hbefore : before h.pts a = (cuts h.pts b).filter (· < a) := by
    ext p
    simp [before,cuts]; grind
  have hs := Finset.sum_filter_add_sum_filter_not (cuts h.pts b) (· < a) h.c
  rw [← hbefore, ← eq] at hs
  have hright := bit_bounds (b ∈ S)
  rw [h.eval] at hright
  rw [abs_le]
  omega

theorem Jumps.cap_sum (h : Jumps S) (u : ℂ) (hu : ‖u‖ = 1) (t : ℝ) :
    (∑ p ∈ h.pts, if t ≤ (u * osc p.val).re then h.c p else 0) ≤ 1 := by
  rw [← Finset.sum_filter]
  rcases cap_interval u hu t with he | he
  · exact (le_abs_self _).trans (h.interval_sum he)
  · have hs := Finset.sum_filter_add_sum_filter_not h.pts
      (fun p => t ≤ (u * osc p.val).re) h.c
    rw [h.total] at hs
    have hl := (abs_le.mp (h.interval_sum he)).1
    omega


/-- Simultaneous strict decrease of all levels, directly from the
unbalanced cap for the signed endpoint set. -/
theorem Jumps.reducing_order (h : Jumps S) (hn : 4 ≤ h.pts.card) :
    ∃ m : ℕ, 0 < m ∧ ∀ j : Fin m,
      ∃ g : Jumps (super S j), g.pts.card < h.pts.card := by
  let z := fun p : h.pts => osc p.val.val
  let c := fun p : h.pts => (h.c p : ℝ)
  have hz : ∀ p, ‖z p‖ = 1 := fun _ => osc_norm _
  have hi : Function.Injective z := fun a b he =>
    Subtype.ext (Subtype.ext (osc_injOn a.val.property b.val.property he))
  have hc : ∀ p, |c p| = 1 := fun p => by
    unfold c
    exact_mod_cast h.sign p p.property
  have hs : ∑ p, c p = 0 := by
    change ∑ p ∈ h.pts.attach, (h.c p : ℝ) = 0
    rw [Finset.sum_attach h.pts (fun p => (h.c p : ℝ))]
    exact_mod_cast h.total
  obtain ⟨m,u,t,hm,hu,_,hbig⟩ := Nazarov.exists_unbalanced_cap z c hz hi hc hs
    (by simpa using hn)
  have : NeZero m := ⟨hm.ne'⟩
  refine ⟨m,hm,fun j => ?_⟩
  obtain ⟨g,hg,hge⟩ := h.fold j
  refine ⟨g,lt_of_le_of_ne hg fun he => ?_⟩
  obtain ⟨hpts,hinj,hd⟩ := hge he
  have hsmall := g.cap_sum u hu t
  rw [hpts, Finset.sum_image hinj] at hsmall
  let w := fun p : U => if t ≤ (u * osc p.val ^ m).re then h.c p else 0
  have heq : ∑ p ∈ h.pts, w p ≤ 1 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun p hp => ?_)) hsmall
    rw [times_osc, hd p hp]
  apply not_lt_of_ge (show (∑ p, if t ≤ (u * z p ^ m).re then c p else 0) ≤ 1 from ?_) hbig
  have hbound : (∑ p ∈ h.pts.attach, (w p : ℝ)) ≤ 1 := by
    rw [Finset.sum_attach h.pts (fun p => (w p : ℝ))]
    exact_mod_cast heq
  simpa [w,z,c,Finset.attach] using hbound

end RieszBases.Folding
