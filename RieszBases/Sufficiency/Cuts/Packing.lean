module

public import Mathlib

@[expose] public section

/-!
# Packing a finite family of ordered dyadic cubes

Represent each subdivision by one digit in base 2^k. We order the
digits by a linear extension of the coordinatewise order on bit
vectors. If the assigned scalar locations are at least one of the
two digit intervals apart in both scales, the corresponding cubes
are separated in an oriented coordinate.
-/

open Set

noncomputable section
namespace RieszBases.Cuts.Packing

variable (I : Type) [Fintype I]

def radix := 2 ^ Fintype.card I
def side (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
def mass (n : ℕ) := side n ^ Fintype.card I

theorem side_pos (n : ℕ) : 0 < side n := by unfold side; positivity
theorem mass_pos (n : ℕ) : 0 < mass I n := pow_pos (side_pos n) _
theorem radix_pos : (0 : ℝ) < radix I := by unfold radix; positivity

theorem mass_step (n : ℕ) : (radix I : ℝ) * mass I (n+1) = mass I n := by
  simp only [radix,mass,side,Nat.cast_pow,Nat.cast_ofNat,pow_succ,← mul_pow]
  ring_nf

abbrev Bits := LinearExtension (I → Fin 2)

instance bitFintype : Fintype (Bits I) := by
  classical
  exact inferInstanceAs (Fintype (I → Fin 2))

theorem bitCard : Fintype.card (Bits I) = radix I := by
  classical
  change Fintype.card (I → Fin 2) = _
  rw [Fintype.card_fun,Fintype.card_fin]; rfl

def digit (i : Fin (radix I)) : I → Fin 2 :=
  Fintype.orderIsoFinOfCardEq (Bits I) (bitCard I) i

theorem digit_lt {i j : Fin (radix I)} (h : i < j) : ∃ k, digit I i k < digit I j k := by
  by_contra! h'
  have he : digit I j ≤ digit I i := h'
  have hh := toLinearExtension.monotone he
  exact not_le_of_gt ((Fintype.orderIsoFinOfCardEq (Bits I) (bitCard I)).strictMono h) hh

abbrev T := ↥(Set.Ico (0 : ℝ) 1)

def head (x : T) : Fin (radix I) :=
  ⟨⌊(radix I : ℝ) * x.val⌋₊,
    (Nat.floor_lt (mul_nonneg (radix_pos I).le x.property.1)).mpr
      (mul_lt_of_lt_one_right (radix_pos I) x.property.2)⟩

def tail (x : T) : T :=
  ⟨(radix I : ℝ) * x.val - (head I x).val,
    sub_nonneg.mpr (Nat.floor_le (mul_nonneg (radix_pos I).le x.property.1)),
    sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩

def lower : ℕ → T → I → ℝ
  | 0,_,_ => 0
  | n+1,x,i => ((digit I (head I x) i).val + lower n (tail I x) i) / 2

theorem lower_spec (n : ℕ) (x : T) (i : I) :
    0 ≤ lower I n x i ∧ lower I n x i + side n ≤ 1 := by
  induction n generalizing x with
  | zero => simp [lower,side]
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih (tail I x)
    have h₃ : ((digit I (head I x) i).val : ℝ) ≤ 1 := by
      exact_mod_cast Nat.le_of_lt_succ (digit I (head I x) i).isLt
    rw [lower,show side (n+1) = side n / 2 by simp [side,pow_succ,div_eq_mul_inv]]
    constructor
    · positivity
    · linarith

theorem separates (n m : ℕ) (x y : T)
    (hx : x.val + mass I n ≤ y.val) (hy : x.val + mass I m ≤ y.val) :
    ∃ i, lower I n x i + side n ≤ lower I m y i := by
  induction n generalizing m x y with
  | zero =>
    simp [mass,side] at hx
    linarith [x.property.1,y.property.2]
  | succ n ih =>
    cases m with
    | zero =>
      simp [mass,side] at hy
      linarith [x.property.1,y.property.2]
    | succ m =>
      have hxy : x.val ≤ y.val := (le_add_of_nonneg_right (mass_pos I _).le).trans hx
      have hh : head I x ≤ head I y :=
        Nat.floor_mono (mul_le_mul_of_nonneg_left hxy (radix_pos I).le)
      have hs : side (n+1) = side n / 2 := by simp [side,pow_succ,div_eq_mul_inv]
      rcases hh.eq_or_lt with he | hl
      · have go (k : ℕ) (h : x.val + mass I (k+1) ≤ y.val) :
            (tail I x).val + mass I k ≤ (tail I y).val := by
          have hm := mul_le_mul_of_nonneg_left h (radix_pos I).le
          rw [mul_add,mass_step] at hm
          simp only [tail,he]
          linarith
        obtain ⟨i,hi⟩ := ih m _ _ (go n hx) (go m hy)
        refine ⟨i,?_⟩
        rw [lower,lower,he,hs]
        linarith
      · obtain ⟨i,hi⟩ := digit_lt I hl
        have h₁ := (lower_spec I n (tail I x) i).2
        have h₂ := (lower_spec I m (tail I y) i).1
        have h₃ : ((digit I (head I x) i).val : ℝ) + 1 ≤ (digit I (head I y) i).val := by
          exact_mod_cast (show (digit I (head I x) i).val + 1 ≤ _ from hi)
        refine ⟨i,?_⟩
        rw [lower,lower,hs]
        linarith


variable {D : Type} [Fintype D]

/-- Scalar locations with enough separation even if the two scales
are widely different. -/
theorem locations (r : D → ℕ) (hinj : Function.Injective r)
    (n : D → ℕ) (h : 2 * ∑ i, mass I (n i) ≤ 1) :
    ∃ x : D → T, ∀ i j, r i < r j →
      (x i).val + mass I (n i) + mass I (n j) ≤ (x j).val := by
  classical
  let w := fun i => mass I (n i)
  let a := fun i => ∑ j : D, if r j < r i then w j else 0
  have hw (i) : 0 < w i := mass_pos I _
  have hs (i) : a i + w i = ∑ j : D, if r j ≤ r i then w j else 0 := by
    have e (j) : (if r j ≤ r i then w j else 0) =
        (if r j < r i then w j else 0) + (if i = j then w j else 0) := by
      by_cases hij : i = j
      · simp [hij]
      · simp [hij,le_iff_lt_or_eq,hinj.eq_iff,Ne.symm hij]
    simp_rw [e,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rfl
  have hp (i) : 0 ≤ a i :=
    Finset.sum_nonneg fun j _ => ite_nonneg (hw j).le le_rfl
  have ht (i) : 2 * a i + w i ∈ Ico (0 : ℝ) 1 := by
    have h' : a i + w i ≤ ∑ j, w j := by
      rw [hs]
      exact Finset.sum_le_sum fun j _ => by split; exact le_rfl; exact (hw j).le
    change 2 * ∑ j, w j ≤ 1 at h
    exact ⟨by linarith [hw i,hp i],by linarith [hw i]⟩
  refine ⟨fun i => ⟨_,ht i⟩,fun i j hij => ?_⟩
  have he : a i + w i ≤ a j := by
    rw [hs]
    refine Finset.sum_le_sum fun k _ => ?_
    have := hw k
    split_ifs <;> first | omega | linarith
  change 2 * a i + w i + w i + w j ≤ 2 * a j + w j
  linarith

theorem packed {a : ℝ} (ha : 0 < a) (hk : 0 < Fintype.card I)
    (r : D → ℕ) (hinj : Function.Injective r) (R : D → ℝ)
    (hR : ∀ i, 0 < R i)
    (h : 2 * ∑ i, R i ^ Fintype.card I ≤ (a/16) ^ Fintype.card I) :
    ∃ (l : D → ℝ) (u : D → I → ℝ),
      (∀ i, 8 * R i ≤ l i ∧ l i ≤ a) ∧
      (∀ i k, l i ≤ u i k ∧ u i k ≤ a) ∧
      ∀ i j, r i < r j → ∃ k, u j k ≤ u i k - l i := by
  have hsmall (i : D) : R i ≤ a / 16 := by
    have h₀ : R i ^ Fintype.card I ≤ ∑ j, R j ^ Fintype.card I :=
      Finset.single_le_sum (f := fun j => R j ^ Fintype.card I)
        (fun j _ => pow_nonneg (hR j).le _) (Finset.mem_univ i)
    apply (pow_le_pow_iff_left₀ (hR i).le (by positivity) hk.ne').mp
    linarith [pow_nonneg (hR i).le (Fintype.card I)]
  have he (i) : ∃ n, 8 * R i ≤ a * side n ∧ a * side n ≤ 16 * R i := by
    have hp : 0 < 8 * R i / a := by have := hR i; positivity
    obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near_of_lt_one hp
      ((div_le_one ha).mpr (by linarith [hsmall i]))
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [pow_succ,lt_div_iff₀ ha] at h₁
    rw [div_le_iff₀ ha] at h₂
    exact ⟨n,by unfold side; linarith,by unfold side; linarith⟩
  choose n h₁ h₂ using he
  have hsum : 2 * ∑ i, mass I (n i) ≤ 1 := by
    have hw (i) : mass I (n i) ≤ R i ^ Fintype.card I / (a/16) ^ Fintype.card I := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (side_pos _).le
        ((le_div_iff₀ (by positivity : 0 < a / 16)).mpr (by linarith [h₂ i])) _
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hw i))
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← Finset.sum_div,← mul_div_assoc,div_le_one (by positivity)]
    exact h
  obtain ⟨x,hx⟩ := locations I r hinj n hsum
  refine ⟨fun i => a * side (n i),fun i k => a * (1 - lower I (n i) (x i) k),?_,?_,?_⟩
  · intro i
    exact ⟨h₁ i,(h₂ i).trans (by linarith [hsmall i])⟩
  · intro i k
    have ⟨hl,hu⟩ := lower_spec I (n i) (x i) k
    exact ⟨mul_le_mul_of_nonneg_left (by linarith) ha.le,
      mul_le_of_le_one_right ha.le (by linarith)⟩
  · intro i j hij
    have hs := hx i j hij
    obtain ⟨k,hk⟩ := separates I (n i) (n j) (x i) (x j)
      (by linarith [mass_pos I (n j)]) (by linarith [mass_pos I (n i)])
    refine ⟨k,?_⟩
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) ha.le

end RieszBases.Cuts.Packing
