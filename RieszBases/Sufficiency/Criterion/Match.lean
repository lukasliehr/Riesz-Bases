module

public import RieszBases.Sufficiency.Criterion.Back

@[expose] public section

/-!
# The equations in the unshifted coordinates

For each sign the data are read from the unique layer containing the
corresponding point of A. The indexing changes only by countably many
translations, so the exceptional sets remain null.
-/
open Set MeasureTheory Filter

noncomputable section
namespace RieszBases.Criterion.Stage

variable {d N J : ℕ} {P A Z : Set (Space d)} (M : Stage N P A Z J)

def original (g : M.G) (y : Space d) (n : Index d) := M.read g (.inl n) y

def shifted (g : M.G) (y : Space d) (s : Bool) (n : Index d) :=
  M.along g s (y + scaled N n)

def equations (f : Space d → ℂ) (g : M.G) (y : Space d) :=
  M.patch.Matches (fibre N P y) (fibre N A y)
    (fun n => f (y + scaled N n)) (M.original g y) (M.shifted g y)

theorem equations_back (f : Physical P) :
    ∀ᵐ y ∂volume, y ∈ cube N d → M.equations f (M.back f) y := by
  let shift := fun p : Index d × Fin J × Bool × Index d =>
    scaled N p.1 + signed p.2.2.1 (M.steps.t p.2.1) - scaled N p.2.2.2
  filter_upwards [M.back_apply f, ae_add_countable shift (M.back_apply f)] with y hy hh hcy
  constructor
  · intro m hm
    let r : M.allRows := ⟨.inl m,M.row_mem hcy (r := .inl m) hm⟩
    exact (M.transform_base f y m).symm.trans ((hy hcy r hm).symm.trans
      (M.read_value (M.back f) r y hcy hm).symm)
  · intro s n hn
    let x := y + scaled N n
    obtain ⟨j,hj⟩ := M.layer_exists ((M.signed_mem s).mpr (show x ∈ A from hn))
    let l := address N (M.move j s x)
    let z := reduce N (M.move j s x)
    have hz : z ∈ cube N d := reduce_mem M.pos _
    have he : z + scaled N l = M.move j s x := restore _ _
    have hactive : Sum.inr (j,s,l) ∈ M.steps.active M.patch z := by
      change M.steps.undo N j z (s,l) ∈ M.steps.layer j
      rw [M.undo_move _ _ _ _ _ he]
      exact hj
    let r : M.allRows := ⟨_,M.row_mem hz hactive⟩
    have eq : y + shift (n,j,s,l) = z := by
      change y + (scaled N n + signed s (M.steps.t j) - scaled N l) =
        y + scaled N n + signed s (M.steps.t j) - scaled N l
      abel
    have hv := hh (n,j,s,l)
    rw [eq] at hv
    exact (M.transform_kernel f y n j s z l he).symm.trans ((hv hz r hactive).symm.trans
      ((M.read_value _ _ _ hz hactive).symm.trans (M.along_eq _ s hj hz he).symm))


theorem eq_back_of_equations {f : Physical P} {g : M.G}
    (h : ∀ᵐ y ∂volume, y ∈ cube N d → M.equations f g y) : M.back f = g := by
  let shift := fun p : Row d J × Index d => M.offset p.1 - scaled N p.2
  apply Lp.ext
  apply M.ae_model_iff.mpr
  filter_upwards [M.back_apply f,h,ae_add_countable shift h] with z hz h₀ hh hcz r hr
  rw [hz hcz r hr,← M.read_value g r z hcz hr]
  rcases r with ⟨m|⟨j,s,l⟩,hmem⟩
  · rw [M.transform_base]
    exact (h₀ hcz).1 m hr
  let r : Row d J := .inr (j,s,l)
  let x := z + M.offset r
  let n := address N x
  let y := reduce N x
  have he : y + scaled N n = x := restore _ _
  have hx : signed s x = M.steps.undo N j z (s,l) := by
    rw [show x = _ from M.point_undo z j s l,signed_involutive]
  have hj : signed s x ∈ M.steps.layer j := hx.symm ▸
    (show M.steps.undo N j z (s,l) ∈ M.steps.layer j from hr)
  have hA := (M.signed_mem _).mp (M.layer_sub j hj)
  have hn : n ∈ fibre N A y := by change y + scaled N n ∈ A; rwa [he]
  have hm : z + scaled N l = M.move j s x := by
    unfold move x r
    rw [offset,← add_sub_assoc,sub_add_cancel]
  have hy : z + shift (r,n) = y := by
    change z + (M.offset r - scaled N n) = z + M.offset r - scaled N n
    abel
  have hv := hh (r,n)
  rw [hy] at hv
  have hprob := (hv (reduce_mem M.pos _)).2 s n hn
  unfold shifted at hprob
  rw [he,M.along_eq _ s hj hcz hm] at hprob
  exact (M.transform_kernel f y n j s z l (by rw [he]; exact hm)).trans hprob

end RieszBases.Criterion.Stage
