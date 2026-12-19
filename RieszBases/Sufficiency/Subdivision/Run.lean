module

public import RieszBases.Sufficiency.Subdivision.Graph
public import RieszBases.Sufficiency.Subdivision.Nesting
public import RieszBases.Sufficiency.Subdivision.Stock

@[expose] public section

/-!
# An ordered run of boxes over one cell
-/

open Filter Topology MeasureTheory Set Metric
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace RieszBases.Construction.Subdivision

open Criterion Relations

variable {d : ℕ} {P : Set (Space d)} {B : Normal P} {T : Parent B}
  {A : Finset (Plane d)} {M h : ℝ} {p : Space d}
  {s : Finset (Placed T M)} {U : Tile d}

def θ {n : ℕ} (i : Fin n) : ℝ := 2 - (i.val+1 : ℝ)/(n+1 : ℝ)

theorem θ_lower {n : ℕ} (i : Fin n) : 1 < θ i := by
  have he : (i.val:ℝ) < n := by exact_mod_cast i.isLt
  have : (i.val+1 : ℝ)/(n+1 : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  unfold θ; linarith

theorem θ_upper {n : ℕ} (i : Fin n) : θ i < 2 := sub_lt_self _ (by positivity)

theorem θ_anti {n : ℕ} {i j : Fin n} (h : i < j) : θ j < θ i :=
  sub_lt_sub_left (div_lt_div_of_pos_right (add_lt_add_left
    (by exact_mod_cast (show i.val < j.val from h) : (i.val:ℝ) < j.val) _) (by positivity)) _

namespace Form

variable (f : Form s A p U h)

abbrev count := Fintype.card f.Key

def enum : Fin f.count ≃ f.Key := (Fintype.equivFin f.Key).symm

def entry (i : Fin f.count) := f.placed (f.enum i) (θ_lower i) (θ_upper i)

def item (i : Fin f.count) := (f.entry i).tile

def run := List.ofFn f.item

theorem run_mem {X : Tile d} : X ∈ f.run ↔ ∃ i, f.item i = X := List.mem_ofFn

theorem count_pos : 0 < f.count := Fintype.card_pos_iff.mpr ⟨fun i => ⟨0,f.mesh.pos i⟩⟩

theorem run_ne : f.run ≠ [] := by
  intro he
  have hn := congrArg List.length he
  rw [run,List.length_ofFn,List.length_nil] at hn
  exact f.count_pos.ne' hn

theorem run_sep : f.run.Pairwise Separated := by
  refine List.pairwise_ofFn.mpr fun i j hij => ?_
  exact (f.mesh.sep (f.enum.injective.ne hij.ne)).sub
    (fun _ hx => f.sub_mesh _ (θ_lower i) _ hx) (fun _ hx => f.sub_mesh _ (θ_lower j) _ hx)

theorem run_chain : f.run.IsChain (Tile.Nests P) := by
  refine List.isChain_ofFn.mpr fun i hi => ?_
  let j : Fin f.count := ⟨i,Nat.lt_of_succ_lt hi⟩
  let k : Fin f.count := ⟨i+1,hi⟩
  exact f.nests (f.enum j) (f.enum k) (θ_lower j) (θ_lower k) (θ_upper j)
    (θ_anti (show j < k from Nat.lt_succ_self _))

theorem run_inside : ∀ X ∈ f.run, (interior (P ∩ X.carrier)).Nonempty := by
  intro X hx
  obtain ⟨i,rfl⟩ := f.run_mem.mp hx
  exact (f.entry i).inside f.large

theorem run_hits : ∀ X ∈ f.run, X.Hits B := by
  intro X hx
  obtain ⟨i,rfl⟩ := f.run_mem.mp hx
  exact (f.entry i).hits f.large

theorem run_graph (h : d-1 ≤ (chart A).keep.card) : ∀ X ∈ f.run, Nonempty (X.Graph B) := by
  intro X hx
  obtain ⟨i,rfl⟩ := f.run_mem.mp hx
  exact f.graph _ (θ_lower i) (θ_upper i) h

def batch : Batch d :=
  if (chart A).keep.card < d-1 then ⟨f.run,[]⟩ else ⟨[],f.run⟩

theorem all_batch : f.batch.all = f.run := by
  unfold batch
  split <;> simp [Batch.all]

theorem batch_valid : f.batch.Valid B := by
  have h := f.run_sep
  unfold batch
  split_ifs with hc
  · exact ⟨by simpa [Batch.all] using h,f.run_inside,f.run_hits,f.run_chain,by simp⟩
  exact ⟨by simpa [Batch.all] using h,by simp,by simp,by simp,f.run_graph (not_lt.mp hc)⟩

open Classical in
def stock : Stock T M where
  batch := f.batch
  seen := Finset.univ.image f.entry
  valid := f.batch_valid
  mem X := by
    rw [f.all_batch,f.run_mem]
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    exact ⟨fun ⟨i,hi⟩ => ⟨_,⟨i,rfl⟩,hi⟩,fun ⟨_,⟨i,rfl⟩,he⟩ => ⟨i,he⟩⟩
  displacement R hR := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hR
    rfl

theorem stock_mem {X : Tile d} : X ∈ f.stock.batch.all ↔ ∃ i, f.item i = X := by
  change X ∈ f.batch.all ↔ _
  rw [f.all_batch,f.run_mem]

theorem stock_sub {X : Tile d} (hX : X ∈ f.stock.batch.all) : X.carrier ⊆ U.carrier := by
  obtain ⟨i,rfl⟩ := f.stock_mem.mp hX
  exact f.sub_cell _ (θ_lower i)

theorem stock_old {X : Tile d} (hX : X ∈ f.stock.batch.all) {R : Placed T M} (hR : R ∈ s) :
    Separated X R.tile := by
  obtain ⟨i,rfl⟩ := f.stock_mem.mp hX
  exact f.old_separated _ (θ_lower i) (θ_upper i) hR

theorem stock_cover {x : Space d} (hx : x ∈ U.carrier) :
    ∃ R ∈ f.stock.seen, Touch A R ∧ x ∈ cylinder (chart A).keep R.tile := by
  classical
  obtain ⟨j,hj⟩ := f.mesh.cover hx
  obtain ⟨i,rfl⟩ := f.enum.surjective j
  have hi : f.entry i ∈ f.stock.seen := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  refine ⟨f.entry i,hi,⟨_,(f.entry i).mem f.large,(f.openFace _).mem⟩,?_⟩
  change x ∈ cylinder (chart A).keep (f.boxAt (f.enum i) (θ i) (θ_lower i))
  rw [f.cylinder_eq]
  exact fun k _ => hj k

theorem stock_ne (hc : (chart A).keep.card < d-1) : f.stock.batch.low ≠ [] := by
  change f.batch.low ≠ []
  rw [batch,ite_eq_left hc]
  exact f.run_ne

end Form

end RieszBases.Construction.Subdivision
