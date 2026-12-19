module

public import RieszBases.Sufficiency.GraphSplit.Row
public import RieszBases.Sufficiency.GraphSplit.Nest
public import RieszBases.Sufficiency.GraphSplit.Partition

@[expose] public section

/-!
# Replacing a small-area graph box by a row of nested thin bands
-/
open Set MeasureTheory Filter Topology
open scoped Pointwise InnerProductSpace RealInnerProductSpace

noncomputable section
namespace RieszBases.Construction.Subdivision.Tile.Graph

open Criterion Relations

variable {N d : ℕ} {P : Set (Space d)} {B : Normal P} {T : Tile d}
    (h : T.Graph B)

def base := Finset.univ.erase h.k

theorem mem_base (i : Fin d) : i ∈ h.base ↔ i ≠ h.k := by simp [base]

theorem card_base : h.base.card = d-1 := by simp [base]

def scale := (d+1 : ℝ) * (4 * h.slope)

theorem scale_pos : 0 < h.scale := by
  have hs : 0 < h.slope := one_pos.trans_le h.slope_ge
  unfold scale; positivity

theorem mesh_exists_small {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : ℝ) (_q : Mesh T h.base (fun _ => ρ)), 0 < ρ ∧ h.scale * ρ < ε ∧
      ∀ x ∈ T.carrier,
        T.lo h.k + 2*h.slope*ρ ≤ h.height x ∧ h.height x + 2*h.slope*ρ ≤ T.hi h.k := by
  obtain ⟨r,hr,hmargin⟩ := h.margin
  have hh : ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      h.scale * ρ < ε ∧ 2*h.slope*ρ < r ∧ ∀ i, ρ < T.width i := by
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    have ha : Continuous (fun x => h.scale * x) := by fun_prop
    have hb : Continuous (fun x => 2 * h.slope * x) := by fun_prop
    exact (ha.continuousAt.eventually_lt continuousAt_const (by simpa using hε)).and
      ((hb.continuousAt.eventually_lt continuousAt_const (by simpa using hr)).and
        (eventually_all.mpr fun i => gt_mem_nhds (T.width_pos i)))
  obtain ⟨ρ,⟨he,hρ,hsmall⟩,hp⟩ := (hh.and self_mem_nhdsWithin).exists
  obtain ⟨q⟩ := mesh_exists T h.base (fun _ => ρ) (fun _ => hp) (fun i => (hsmall i).le)
  exact ⟨ρ,q,hp,he,fun x hx => by
    have := hmargin x hx
    constructor <;> linarith⟩

private theorem radii (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ r : Fin n → ℝ, (∀ i, a < r i ∧ r i ≤ 2*a) ∧
      ∀ i j, i < j → r j < r i := by
  refine ⟨fun i => a + a / ((i.val : ℝ) + 1),fun i => ?_,fun i j hij => ?_⟩
  · exact ⟨lt_add_of_pos_right _ (by positivity),by
      have := div_le_self ha.le (show (1:ℝ) ≤ i.val+1 by simp)
      linarith⟩
  · have he : (i.val : ℝ) < j.val := by exact_mod_cast hij
    exact add_lt_add_right (div_lt_div_of_pos_left ha (by positivity) (by linarith)) _

theorem residual {ε : ℝ} (hε : 0 < ε) :
    ∃ R : Row B, R.Within T ∧ R.Small ε ∧
      R.budget ≤ h.scale ^ (d-1) * T.area h.base ∧
      ∀ N, 0 < N → R.total N = T.cost P N := by
  classical
  obtain ⟨ρ,q,hρ,he,hm⟩ := h.mesh_exists_small hε
  let n := Fintype.card q.Key
  let e : Fin n ≃ q.Key := (Fintype.equivFin _).symm
  let U := fun i => q.cell (e i)
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨fun i => ⟨0,q.pos i⟩⟩
  have hfull (i) : (U i).lo h.k = T.lo h.k ∧ (U i).hi h.k = T.hi h.k :=
    q.cell_full _ _ (by simp [base])
  let g := fun i => h.restrict (q.cell_sub (e i)) (hfull i)
  have hs := h.slope_ge
  obtain ⟨r,hr,hlt⟩ := radii n (show 0 < h.slope * ρ from mul_pos (by linarith) hρ)
  have hw (i k) (hk : k ≠ (g i).k) : (U i).width k ≤ 2 * ρ := by
    rw [show (U i).width k = q.step k from q.cell_width _ _]
    exact q.hi k ((h.mem_base _).mpr hk)
  have hp (i) : 0 < r i := by nlinarith [(hr i).1]
  let Q := fun i => (g i).band (r i) (hp i)
  have hsub (i) : (Q i).carrier ⊆ (U i).carrier := by
    apply (g i).band_sub
    have hh := hm (U i).mid (q.cell_sub _ (U i).mid_mem)
    change (U i).lo h.k + r i ≤ h.height (U i).mid ∧ h.height (U i).mid + r i ≤ (U i).hi h.k
    rw [(hfull i).1,(hfull i).2]
    constructor <;> nlinarith [(hr i).2]
  let G := fun i => (g i).subgraph (hsub i)
    ((g i).band_slope (hp i) hρ (hw i) (hr i).1)
  have hdiam (i) : Metric.diam (Q i).carrier ≤ h.scale * ρ := by
    refine ((g i).band_diam (hp i) hρ (hw i) (by nlinarith [(hr i).1])).trans ?_
    unfold scale
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [(hr i).2]) (by positivity)
  have hnest (i j : Fin n) (hij : i.val + 1 = j.val) : (Q i).Nests P (Q j) := by
    have hwd (k) : (U i).width k = (U j).width k :=
      (q.cell_width _ _).trans (q.cell_width _ _).symm
    exact (g i).nests (g j) rfl rfl (fun k _ => hwd k) (hp i) (hp j)
      (hlt i j (by omega)) (hsub i)
  let R : Row B := ⟨n,Q,hn,fun i => (G i).inside,fun i => (G i).hits,hnest,
    fun i j h => (q.sep (e.injective.ne h)).sub (hsub i) (hsub j)⟩
  refine ⟨R,fun i => (hsub i).trans (q.cell_sub _),fun i => (hdiam i).trans_lt he,?_,?_⟩
  · have hb := q.card_bound hρ.le (fun _ _ => le_rfl)
    rw [h.card_base] at hb
    change ∑ i : Fin n, (Q i).size ≤ _
    calc
      _ ≤ ∑ _ : Fin n, (h.scale * ρ)^(d-1) :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ Metric.diam_nonneg (hdiam i) _
      _ = h.scale^(d-1) * ((n:ℝ) * ρ^(d-1)) := by simp [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (pow_nonneg h.scale_pos.le _)
  · intro N hN
    change ∑ i : Fin n, (Q i).cost P N = _
    rw [← q.cost_sum P hN]
    refine Fintype.sum_equiv e _ _ fun i => ?_
    have eq (s : Space d) :
        tcharge N s (P ∩ (Q i).carrier) = tcharge N s (P ∩ (U i).carrier) :=
      (G i).tcharge_eq (g i) hN s s rfl rfl rfl fun k hk =>
        by change k ≠ (g i).k at hk; simp [Q,band,hk]
    exact congrArg₂ (· - ·) (eq (U i).delta) (eq 0)

end RieszBases.Construction.Subdivision.Tile.Graph
