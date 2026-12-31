import ErdosGraph3.ShadowTrimAllocate
import Mathlib.Data.Fintype.Powerset

/-!
# Labelling each extra common point

For every unordered pair of edges, issue one ticket per
point of the intersection except for a single representative.
The degree of an edge in this multigraph is bounded by its load.
-/

noncomputable section
namespace Bounds1178.Trim
open Finset Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H E F : Finset (Finset V)} {h k κ n r a b d : ℕ}
  {e f g j D : Finset V} {i x y z u v : V} {p q : V × V}
  {ε δ : ℝ}

def strip (D : Finset V) := if p : D.Nonempty then D.erase p.choose else ∅

lemma strip_card (D : Finset V) : #(strip D) = #D-1 := by
  unfold strip
  split
  next p => exact card_erase_of_mem p.choose_spec
  next p => simp [not_nonempty_iff_eq_empty.mp p]

lemma strip_sub (D : Finset V) : strip D ⊆ D := by
  unfold strip
  split
  · exact erase_subset _ _
  · exact empty_subset _

def Ticket (H : Finset (Finset V)) :=
  {p : Finset (Finset V) × V // ∃ e ∈ H, ∃ f ∈ H, e ≠ f ∧
    p.1 = {e,f} ∧ p.2 ∈ strip (e ∩ f)}

instance [Fintype V] : Fintype (Ticket H) := by unfold Ticket; infer_instance

def ends (t : Ticket H) := t.val.1

lemma ends_size (t : Ticket H) : #(ends t) = 2 := by
  obtain ⟨e,_,f,_,d,u,_⟩ := t.property
  rw [ends,u,card_pair d]

lemma incident (t : Ticket H) (p : e ∈ ends t) :
    ∃ f ∈ rivals H e, ends t = {e,f} ∧ t.val.2 ∈ strip (e ∩ f) := by
  obtain ⟨a,i,b,j,d,u,v⟩ := t.property
  have m : 0 < #(strip (a ∩ b)) := card_pos.mpr ⟨_,v⟩
  rw [strip_card] at m
  rw [ends,u,mem_insert,mem_singleton] at p
  rcases p with rfl|rfl
  · exact ⟨b,mem_rivals.mpr ⟨j,d,by omega⟩,u,v⟩
  · refine ⟨a,mem_rivals.mpr ⟨i,d.symm,?_⟩,?_,?_⟩
    · rw [inter_comm]
      omega
    · rw [ends,u,pair_comm]
    · rwa [inter_comm]

theorem incidence_bound (S : Finset (Ticket H)) (e : Finset V) :
    #(S.filter (fun t => e ∈ ends t)) ≤ load H e := by
  let row (f : Finset V) := (strip (e ∩ f)).image (fun x => (({e,f}:Finset (Finset V)),x))
  have a : (S.filter (fun t => e ∈ ends t)).image (fun t => t.val) ⊆
      (rivals H e).biUnion row := by
    intro p m
    obtain ⟨t,q,rfl⟩ := mem_image.mp m
    obtain ⟨f,w,u,v⟩ := incident t (mem_filter.mp q).2
    refine mem_biUnion.mpr ⟨f,w,mem_image.mpr ⟨_,v,?_⟩⟩
    exact Prod.ext u.symm rfl
  have y := card_le_card a
  rw [card_image_of_injective _ (show Function.Injective (fun t : Ticket H => t.val)
    from Subtype.val_injective)] at y
  refine y.trans (card_biUnion_le.trans (sum_le_sum ?_))
  intro f _
  exact card_image_le.trans (strip_card (e ∩ f)).le

#print axioms strip_card
#print axioms incident
#print axioms incidence_bound
end Bounds1178.Trim
