module

public import RieszBases.Necessity.Ridge.Extrema
public import RieszBases.Necessity.Ridge.Pipeline
public import RieszBases.Necessity.Ridge.Rotation

@[expose] public section

/-!
# Reduction of the facet problem to transverse smallness

The construction uses the four endpoint displacements of the normalized
body. A single tail translation works for both limits at both faces.
-/

open Filter Topology Set MeasureTheory

noncomputable section

namespace RieszBases.Ridge

open Suspension

local notation "E^" n => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {S : Set (E^(n+1))} {u : E^(n+1)}

private theorem top_bottom_layout {K : Set (E^(n+2))} {l r : ℝ} {d : E^(n+2)}
    (hk : IsConvexBody K) (h₁ : Extreme K (topE K) l r) (hl : l < r)
    (hd : d 0 = botE K + topE K) (hs : ∀ x, x ∈ K ↔ d-x ∈ K)
    {t : E^n} {P : Poly n}
    (h : P.K = {x | consE (botE K) (consE (horizontal d-r) t) + x ∈ K}) :
    ∃ p : Layout P, p.H = topE K - botE K ∧ p.L = r-l ∧ p.c = l-(horizontal d-r) := by
  let L := r-l
  let H := topE K - botE K
  let c := l-(horizontal d-r)
  have hlo : SpanAt P 0 0 L := by
    have hh := (extreme_bot hd hs h₁).translated h
    rwa [sub_self,sub_self,show horizontal d-l-(horizontal d-r) = L by unfold L; ring] at hh
  have hup : SpanAt P H c (c+L) := by
    have hh := h₁.translated h
    rwa [show r-(horizontal d-r) = c+L by unfold c L; ring] at hh
  have hht (x : E^(n+2)) (hx : x ∈ P.K) : 0 ≤ x 0 ∧ x 0 ≤ H := by
    rw [h] at hx
    have hy : consE (botE K) (consE (horizontal d-r) t) + x ∈ K := hx
    have h₀ := hk.botE_le hy
    have h₂ := hk.le_topE hy
    simp only [PiLp.add_apply,consE_apply_zero] at h₀ h₂
    unfold H
    constructor <;> linarith
  exact ⟨⟨H,L,c,sub_pos.mpr hk.botE_lt_topE,sub_pos.mpr hl,hht,hlo,hup⟩,rfl,rfl,rfl⟩

private theorem top_bottom_volumes {K : Set (E^(n+2))} {l r : ℝ} {d : E^(n+2)}
    (hd : d 0 = botE K + topE K) (hs : ∀ x, x ∈ K ↔ d-x ∈ K)
    {t : E^n} {P : Poly n}
    (h : P.K = {x | consE (botE K) (consE (horizontal d-r) t) + x ∈ K})
    (p : Layout P) (hH : p.H = topE K - botE K) (hL : p.L = r-l)
    (hc : p.c = l-(horizontal d-r)) {s : ℝ} (hpos : 0 < s)
    (hr : volume.real (sec (sec K (topE K)) r) = s * (faceArea S u).toReal)
    (hl : volume.real (sec (sec K (topE K)) l) = s * (faceArea S (-u)).toReal) :
    Nonempty (Volumes p.ends S u) := by
  refine ⟨⟨s,hpos,?_,?_,?_,?_⟩⟩
  · exact (vol_translated h 0 0).trans (by
      rw [add_zero,add_zero,vol_bot hd hs]; exact hr)
  · exact (vol_translated h 0 p.L).trans (by
      rw [add_zero,hL,show horizontal d-r+(r-l) = horizontal d-l by ring,vol_bot hd hs]
      exact hl)
  · exact (vol_translated h p.H p.c).trans (by
      rw [hH,hc,show botE K+(topE K-botE K) = topE K by ring,
        show horizontal d-r+(l-(horizontal d-r)) = l by ring]
      exact hl)
  · exact (vol_translated h p.H (p.c+p.L)).trans (by
      rw [hH,hc,hL,show botE K+(topE K-botE K) = topE K by ring,
        show horizontal d-r+(l-(horizontal d-r)+(r-l)) = r by ring]
      exact hr)

theorem Normalized.layout (q : Normalized S u) {t : E^n} (ht : ‖t‖ < 1 / 8) :
    ∃ (a b : ℝ) (P : Poly n) (p : Layout P),
      |a| < 1 / 32 ∧ |b| < 1 / 32 ∧
      P.K = {x | consE a (consE b t) + x ∈ q.K} ∧ Nonempty (Volumes p.ends S u) := by
  obtain ⟨d,hd,hs⟩ := symmetry_height q.body q.symm
  let l := botE (sec q.K (topE q.K))
  let r := topE (sec q.K (topE q.K))
  have he : Extreme q.K (topE q.K) l r := extreme_top q.sectionBody
  obtain ⟨z,hz⟩ := (extreme_bot hd hs he).left
  have h₀ : |botE q.K| < 1 / 32 :=
    q.small (consE (botE q.K) (consE (horizontal d-r) z)) hz 0
  have h₁ : |horizontal d-r| < 1 / 32 :=
    q.small (consE (botE q.K) (consE (horizontal d-r) z)) hz (Fin.succ 0)
  have ho : ∀ i, |consE (botE q.K) (consE (horizontal d-r) t) i| < 1 / 8 := by
    intro i
    refine Fin.cases (h₀.trans (by norm_num)) (fun j => ?_) i
    refine Fin.cases (h₁.trans (by norm_num)) (fun k => ?_) j
    exact (abs_coord_le_norm t k).trans_lt ht
  obtain ⟨P,hP⟩ := Poly.translated q.poly q.body.2.2 q.small ho
  obtain ⟨p,hH,hL,hc⟩ := top_bottom_layout q.body he q.sectionBody.botE_lt_topE hd hs hP
  exact ⟨_,_,P,p,h₀,h₁,hP,top_bottom_volumes hd hs hP p hH hL hc q.pos q.right q.left⟩

/-- All analytic inputs still needed from the cutoff construction. -/
def HasTransverse (n : ℕ) : Prop :=
  ∀ D : Data n, ∃ M : StarSubalgebra ℂ (D.W →L[ℂ] D.W), Transverse D M

theorem Normalized.ridge (q : Normalized S u) (ht : HasTransverse n) :
    Nonempty (RidgeData S u) := by
  obtain ⟨D,hg⟩ := exists_stationary q.body.2.1 q.small q.basis q.integral
  obtain ⟨M,ha⟩ := ht D
  obtain ⟨a,r,P,p,ha₀,hr₀,hP,⟨hv⟩⟩ := q.layout D.t_small
  exact p.ridge_of_layout ha (P.limit_bound hP hg ha₀ hr₀) hv

/-- The ridge construction, conditional only on the transverse operator input. -/
theorem exists_ridge_data_of_transverse (ht : HasTransverse n) (C : Set (E^(n+2)))
    (hp : IsPolytope C) (hi : (interior C).Nonempty) (hs : IsCentrallySymmetric C)
    (hb : AdmitsRieszBasisOfExponentials C) :
    let S := sec C (topE C)
    (interior S).Nonempty → ∀ u, ‖u‖ = 1 → Nonempty (RidgeData S u) := by
  intro S hS u hu
  obtain ⟨q⟩ := normalize hp hi hs hb hS hu
  exact q.ridge ht

end RieszBases.Ridge
