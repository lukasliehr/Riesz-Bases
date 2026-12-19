module

public import RieszBases.Sufficiency.Folding.Jumps
public import RieszBases.Sufficiency.Folding.Phase

@[expose] public section

/-!
# Jumps of a folded multiplicity

The count is a constant plus the signed sum of the powered endpoints
up to the current point. All resulting binary levels have weakly fewer
jumps. If a level keeps all jumps, the count differs from this binary
level by a constant.
-/
open Set Finset

noncomputable section
namespace RieszBases.Folding

variable {m : ℕ}

def times (m : ℕ) (p : U) : U :=
  ⟨Int.fract (m * p.val), Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem times_osc (m : ℕ) (p : U) : osc (times m p).val = osc p.val ^ m := by
  rw [osc_pow, ← Int.floor_add_fract ((m : ℝ) * p.val), osc_add, osc_int, one_mul]
  rfl

theorem times_sheet (l : Fin m) (t : U) : times m (sheet l t) = t := by
  apply Subtype.ext
  change Int.fract ((m : ℝ) * (sheet l t).val) = t.val
  rw [sheet_mul, Int.fract_natCast_add, Int.fract_eq_self.mpr t.property]

theorem sheet_le (k l : Fin m) (u t : U) :
    sheet k u ≤ sheet l t ↔ k < l ∨ (k = l ∧ u ≤ t) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt l.isLt
  change (sheet k u).val ≤ (sheet l t).val ↔ _
  rw [← mul_le_mul_iff_right₀ hm, sheet_mul, sheet_mul]
  rcases lt_trichotomy k l with h | rfl | h
  · have he : (k.val : ℝ) + 1 ≤ l.val := by exact_mod_cast h
    exact iff_of_true (by linarith [u.property.2,t.property.1]) (.inl h)
  · simp
  · have he : (l.val : ℝ) + 1 ≤ k.val := by exact_mod_cast h
    exact iff_of_false (by linarith [u.property.1,t.property.2])
      (by simp [h.not_gt, h.ne'])

theorem sheet_threshold [NeZero m] (p : U) :
    ∃ b : ℤ, ∀ t, ∑ l : Fin m, bit (p ≤ sheet l t) = b + bit (times m p ≤ t) := by
  obtain ⟨k,u,rfl⟩ := exists_sheet (m := m) p
  refine ⟨∑ l : Fin m, bit (k < l), fun t => ?_⟩
  have h (l : Fin m) : bit (sheet k u ≤ sheet l t) =
      bit (k < l) + (if l = k then bit (u ≤ t) else 0) := by
    by_cases h : l = k
    · simp [bit,h,sheet_le]
    · simp [bit,h,Ne.symm h,sheet_le]
  simp_rw [h, times_sheet, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

def sheets (m : ℕ) (S : Set U) (t : U) := {l : Fin m | sheet l t ∈ S}
def multiplicity (m : ℕ) (S : Set U) (t : U) : ℤ := (sheets m S t).ncard
def super (S : Set U) (j : Fin m) : Set U := {t | j.val < (sheets m S t).ncard}

theorem multiplicity_sum (m : ℕ) (S : Set U) (t : U) :
    multiplicity m S t = ∑ l : Fin m, bit (sheet l t ∈ S) := by
  classical
  have hset : Finset.univ.filter (fun l : Fin m => sheet l t ∈ S) =
      (sheets m S t).toFinset := by ext; rw [Set.mem_toFinset, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]; rfl
  unfold multiplicity bit
  rw [← Finset.sum_filter, hset, Finset.sum_const, nsmul_eq_mul, mul_one, Set.toFinset_card,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

theorem super_iff (S : Set U) (j : Fin m) (t : U) :
    t ∈ super S j ↔ (j.val : ℤ) < multiplicity m S t := by
  simp [super,multiplicity]

variable {S : Set U}

theorem Jumps.count [NeZero m] (h : Jumps S) :
    ∃ b : ℤ, ∀ t, multiplicity m S t =
      b + ∑ p ∈ h.pts, if times m p ≤ t then h.c p else 0 := by
  choose B hB using sheet_threshold (m := m)
  refine ⟨∑ _l : Fin m, h.b + ∑ p ∈ h.pts, B p * h.c p, fun t => ?_⟩
  have he (l : Fin m) : bit (sheet l t ∈ S) =
      h.b + ∑ p ∈ h.pts, bit (p ≤ sheet l t) * h.c p := by
    rw [h.eval, cuts, Finset.sum_filter]
    simp [bit, ite_mul]
  rw [multiplicity_sum]
  simp_rw [he, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ), add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_mul, hB, add_mul]
  simp [bit, ite_mul]


private theorem threshold_jump {a c k : ℤ} (hc : |c| = 1)
    (h : bit (k < a + c) - bit (k < a) ≠ 0) :
    bit (k < a + c) - bit (k < a) = c := by
  rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hc
  unfold bit at *
  split_ifs at * <;> omega

/-- Each level can only lose jumps. If none are lost, the powered
points are distinct and their jumps are exactly the original signs. -/
theorem Jumps.fold [NeZero m] (h : Jumps S) (j : Fin m) :
    ∃ h' : Jumps (super S j), h'.pts.card ≤ h.pts.card ∧
      (h'.pts.card = h.pts.card →
        h'.pts = h.pts.image (times m) ∧ Set.InjOn (times m) h.pts ∧
          ∀ p ∈ h.pts, h'.c (times m p) = h.c p) := by
  classical
  obtain ⟨b,hb⟩ := h.count (m := m)
  let r := h.pts.image (times m)
  let v := fun u : Finset U => b + ∑ p ∈ h.pts, if times m p ∈ u then h.c p else 0
  let f := fun u => bit ((j.val : ℤ) < v u)
  have he (t : U) : bit (t ∈ super S j) = f (cuts r t) := by
    rw [super_iff, hb]
    have hv : v (cuts r t) = b + ∑ p ∈ h.pts, if times m p ≤ t then h.c p else 0 := by
      unfold v
      congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      simp [cuts, r, Finset.mem_image_of_mem _ hp]
    exact congrArg (fun z => bit ((j.val : ℤ) < z)) hv.symm
  have hf (u) : 0 ≤ f u ∧ f u ≤ 1 := bit_bounds _
  have h0 : f r = f ∅ := by
    have hv : v r = b + ∑ p ∈ h.pts, h.c p := by
      unfold v
      congr 1
      exact Finset.sum_congr rfl fun p hp => ite_eq_left (Finset.mem_image_of_mem _ hp)
    unfold f
    rw [hv,h.total]
    simp [v]
  let g := normalize r f he hf h0
  have hs : g.pts ⊆ r := Finset.filter_subset _ _
  have hr : r.card ≤ h.pts.card := Finset.card_image_le
  refine ⟨g,(Finset.card_le_card hs).trans hr,fun heq => ?_⟩
  have hgr : g.pts = r := Finset.eq_of_subset_of_card_le hs (heq.symm ▸ hr)
  have hi : Set.InjOn (times m) h.pts :=
    Finset.card_image_iff.mp (le_antisymm hr (by change h.pts.card ≤ r.card; rw [← hgr, heq]))
  refine ⟨hgr,hi,fun p hp => ?_⟩
  let q := times m p
  have hq : q ∈ r := Finset.mem_image_of_mem _ hp
  have hn : diff r f q ≠ 0 :=
    (Finset.mem_filter.mp (show q ∈ g.pts from hgr.symm ▸ hq)).2
  have hstep : v (cuts r q) = v (before r q) + h.c p := by
    have e (x : U) (hx : x ∈ h.pts) : (if times m x ∈ cuts r q then h.c x else 0) =
        (if times m x ∈ before r q then h.c x else 0) + (if x = p then h.c x else 0) := by
      by_cases hxp : x = p
      · subst x
        simp [cuts, before, hq, q]
      · have hnq : times m x ≠ q := fun h => hxp (hi hx hp h)
        simp [cuts, before, le_iff_lt_or_eq, hnq, hxp]
    unfold v
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left hp,
      add_assoc]
  change diff r f q = h.c p
  unfold diff at hn ⊢
  unfold f at hn ⊢
  rw [hstep] at hn ⊢
  exact threshold_jump (h.sign p hp) hn

end RieszBases.Folding
