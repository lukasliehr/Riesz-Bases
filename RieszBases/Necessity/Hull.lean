module

public import RieszBases.Toolkit.KrylovBogolyubov

@[expose] public section

/-!
# The hull of a frequency set

Configurations `ω : ℤ^d → Bool` encode subsets of `ℤ^d`; they form a compact metrizable space on
which `ℤ^d` acts by shifts. Given coefficients `c : ℤ^d → ℂ` (later: the Fourier coefficients of
`𝟙_Ω` on the torus) and `γ`, the hull `hullSet c γ` consists of the configurations `ω` for which
the Toeplitz form of `c` and the diagonal form of `ω` differ by at most `γ` on all finitely
supported vectors (`FormBound`). The hull is closed and shift invariant; if it is nonempty it
carries a shift-invariant probability measure (Krylov–Bogolyubov).
-/

open MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace RieszBases

variable {d : ℕ}

/-- Configurations: subsets of `ℤ^d`, as Boolean functions. -/
abbrev Config (d : ℕ) := (Fin d → ℤ) → Bool

/-- The shift `(shift k ω) m = ω (m - k)`, which maps a set `A` to `A + k`. -/
def shift (k : Fin d → ℤ) (ω : Config d) : Config d := fun m => ω (m - k)

theorem shift_apply (k : Fin d → ℤ) (ω : Config d) (m : Fin d → ℤ) :
    shift k ω m = ω (m - k) := rfl

theorem continuous_shift (k : Fin d → ℤ) : Continuous (shift (d := d) k) :=
  continuous_pi fun m => continuous_apply (m - k)

theorem shift_add (k l : Fin d → ℤ) (ω : Config d) : shift (k + l) ω = shift k (shift l ω) := by
  funext m
  simp only [shift_apply]
  congr 1
  abel

theorem shift_zero (ω : Config d) : shift 0 ω = ω := by
  funext m
  simp [shift_apply]

/-- The Toeplitz form `∑_{m,n ∈ S} conj(u m) u n c(n - m)`. -/
noncomputable def toepForm (c : (Fin d → ℤ) → ℂ) (S : Finset (Fin d → ℤ)) (u : (Fin d → ℤ) → ℂ) : ℂ :=
  ∑ m ∈ S, ∑ n ∈ S, conj (u m) * u n * c (n - m)

/-- The diagonal form `∑_{n ∈ S, ω n} |u n|²`. -/
noncomputable def diagForm (ω : Config d) (S : Finset (Fin d → ℤ)) (u : (Fin d → ℤ) → ℂ) : ℂ :=
  ∑ n ∈ S, if ω n = true then ((‖u n‖ ^ 2 : ℝ) : ℂ) else 0

/-- The form bound `|⟪(T_c - Q_ω) u, u⟫| ≤ γ ‖u‖²` on finitely supported vectors. -/
def FormBound (c : (Fin d → ℤ) → ℂ) (γ : ℝ) (ω : Config d) : Prop :=
  ∀ (S : Finset (Fin d → ℤ)) (u : (Fin d → ℤ) → ℂ),
    ‖toepForm c S u - diagForm ω S u‖ ≤ γ * ∑ n ∈ S, ‖u n‖ ^ 2

/-- The hull. -/
def hullSet (c : (Fin d → ℤ) → ℂ) (γ : ℝ) : Set (Config d) := {ω | FormBound c γ ω}

theorem continuous_diagForm (S : Finset (Fin d → ℤ)) (u : (Fin d → ℤ) → ℂ) :
    Continuous fun ω : Config d => diagForm ω S u := by
  unfold diagForm
  refine continuous_finsetSum _ fun n _ => ?_
  exact (continuous_of_discreteTopology
    (f := fun b : Bool => if b = true then ((‖u n‖ ^ 2 : ℝ) : ℂ) else 0)).comp
    (continuous_apply n)

theorem isClosed_hullSet (c : (Fin d → ℤ) → ℂ) (γ : ℝ) : IsClosed (hullSet c γ) := by
  have : hullSet c γ = ⋂ S : Finset (Fin d → ℤ), ⋂ u : (Fin d → ℤ) → ℂ,
      {ω | ‖toepForm c S u - diagForm ω S u‖ ≤ γ * ∑ n ∈ S, ‖u n‖ ^ 2} := by
    ext ω
    simp [hullSet, FormBound]
  rw [this]
  exact isClosed_iInter fun S => isClosed_iInter fun u =>
    isClosed_le (continuous_const.sub (continuous_diagForm S u)).norm continuous_const

theorem formBound_shift {c : (Fin d → ℤ) → ℂ} {γ : ℝ} {ω : Config d} (h : FormBound c γ ω)
    (k : Fin d → ℤ) : FormBound c γ (shift k ω) := by
  intro S u
  set e : (Fin d → ℤ) ↪ (Fin d → ℤ) := (Equiv.subRight k).toEmbedding with he
  have he' : ∀ n, e n = n - k := fun n => rfl
  set u' : (Fin d → ℤ) → ℂ := fun n => u (n + k) with hu'
  have h1 : ∑ n ∈ S.map e, ‖u' n‖ ^ 2 = ∑ n ∈ S, ‖u n‖ ^ 2 := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [hu', he']
  have h2 : toepForm c (S.map e) u' = toepForm c S u := by
    simp only [toepForm, Finset.sum_map, he', hu', sub_add_cancel]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    congr 2
    abel
  have h3 : diagForm ω (S.map e) u' = diagForm (shift k ω) S u := by
    simp only [diagForm, Finset.sum_map, he', hu', sub_add_cancel, shift_apply]
    rfl
  have := h (S.map e) u'
  rwa [h1, h2, h3] at this

/-- The configuration of a set. -/
noncomputable def configOf (A : Set (Fin d → ℤ)) : Config d := by
  classical
  exact fun n => decide (n ∈ A)

theorem configOf_eq_true {A : Set (Fin d → ℤ)} {n : Fin d → ℤ} :
    configOf A n = true ↔ n ∈ A := by
  classical
  simp [configOf]

/-! ### The hull as a compact space with a `ℤ^d` action -/

/-- The hull, as a type. -/
abbrev Hull (c : (Fin d → ℤ) → ℂ) (γ : ℝ) := ↥(hullSet (d := d) c γ)

variable (c : (Fin d → ℤ) → ℂ) (γ : ℝ)

instance : CompactSpace (Hull c γ) :=
  isCompact_iff_compactSpace.1 (isClosed_hullSet c γ).isCompact

/-- The shift action on the hull. -/
def hullAct (k : Fin d → ℤ) (ω : Hull c γ) : Hull c γ :=
  ⟨shift k ω.1, formBound_shift ω.2 k⟩

theorem hullAct_val (k : Fin d → ℤ) (ω : Hull c γ) : (hullAct c γ k ω).1 = shift k ω.1 := rfl

theorem continuous_hullAct (k : Fin d → ℤ) : Continuous (hullAct c γ k) :=
  ((continuous_shift k).comp continuous_subtype_val).subtype_mk _

theorem hullAct_add (k l : Fin d → ℤ) (ω : Hull c γ) :
    hullAct c γ (k + l) ω = hullAct c γ k (hullAct c γ l ω) :=
  Subtype.ext (shift_add k l ω.1)

theorem hullAct_zero (ω : Hull c γ) : hullAct c γ 0 ω = ω :=
  Subtype.ext (shift_zero ω.1)

theorem hullAct_neg_hullAct (k : Fin d → ℤ) (ω : Hull c γ) :
    hullAct c γ (-k) (hullAct c γ k ω) = ω := by
  rw [← hullAct_add, neg_add_cancel, hullAct_zero]

theorem hullAct_hullAct_neg (k : Fin d → ℤ) (ω : Hull c γ) :
    hullAct c γ k (hullAct c γ (-k) ω) = ω := by
  rw [← hullAct_add, add_neg_cancel, hullAct_zero]

/-- The shift by `k` as a homeomorphism of the hull. -/
def hullHomeo (k : Fin d → ℤ) : Hull c γ ≃ₜ Hull c γ where
  toFun := hullAct c γ k
  invFun := hullAct c γ (-k)
  left_inv := hullAct_neg_hullAct c γ k
  right_inv := hullAct_hullAct_neg c γ k
  continuous_toFun := continuous_hullAct c γ k
  continuous_invFun := continuous_hullAct c γ (-k)

theorem measurableEmbedding_hullAct (k : Fin d → ℤ) : MeasurableEmbedding (hullAct c γ k) :=
  (hullHomeo c γ k).measurableEmbedding

/-- A shift-invariant probability measure on a nonempty hull. -/
theorem exists_hullMeasure (hne : (hullSet (d := d) c γ).Nonempty) :
    ∃ ν : Measure (Hull c γ), IsProbabilityMeasure ν ∧
      ∀ k, MeasurePreserving (hullAct c γ k) ν ν :=
  exists_invariant_probabilityMeasure (hullAct c γ) (continuous_hullAct c γ) (hullAct_add c γ)
    ⟨hne.some, hne.some_mem⟩

end RieszBases
