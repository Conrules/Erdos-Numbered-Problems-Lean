import ErdosGraph3.SparseSetExtract
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Vertex sets of families of edges

For the sampling argument an edge is an r-subset of a finite
vertex set. A family of edges is itself a finite set. Its order
is the cardinality of the union of its edges.
-/

noncomputable section
namespace Bounds766.Rank
open Finset Bounds766.Occupancy
open scoped Classical

variable {V : Type*} {a b r k n m d s t : ℕ} {A B U S P Q : Finset (Finset V)}
  {e f g : Finset V}

def verts (A : Finset (Finset V)) : Finset V := A.biUnion id

def order (A : Finset (Finset V)) := #(verts A)

def Uniform (r : ℕ) (U : Finset (Finset V)) := ∀ ⦃e⦄, e ∈ U → #e = r

@[simp] lemma mem_verts {x : V} : x ∈ verts A ↔ ∃ e ∈ A, x ∈ e := by
  simp [verts]

lemma verts_mono (w : A ⊆ B) : verts A ⊆ verts B := by
  intro x hx
  obtain ⟨e,h,u⟩ := mem_verts.mp hx
  exact mem_verts.mpr ⟨e,w h,u⟩

lemma edge_sub (h : e ∈ A) : e ⊆ verts A := fun _ m => mem_verts.mpr ⟨e,h,m⟩

lemma order_mono (w : A ⊆ B) : order A ≤ order B := card_le_card (verts_mono w)

lemma verts_union (A B : Finset (Finset V)) : verts (A ∪ B) = verts A ∪ verts B := by
  ext x
  simp [or_and_right,exists_or]

lemma submodular (A B : Finset (Finset V)) :
    order (A ∪ B) + order (A ∩ B) ≤ order A + order B := by
  have h : verts (A ∩ B) ⊆ verts A ∩ verts B :=
    subset_inter (verts_mono inter_subset_left) (verts_mono inter_subset_right)
  unfold order
  rw [verts_union]
  exact (Nat.add_le_add_left (card_le_card h) _).trans_eq (card_union_add_card_inter ..)

lemma order_union (A B : Finset (Finset V)) :
    order (A ∪ B) ≤ order A + order B := by
  have := submodular A B
  omega

lemma Uniform.sub (p : Uniform r U) (q : A ⊆ U) : Uniform r A := fun _ h => p (q h)

lemma Uniform.pack (p : Uniform r A) : A ⊆ (verts A).powersetCard r :=
  fun _ h => mem_powersetCard.mpr ⟨edge_sub h,p h⟩

lemma Uniform.size (p : Uniform r A) : #A ≤ (order A).choose r :=
  (card_le_card p.pack).trans_eq (card_powersetCard ..)

lemma Uniform.lower (p : Uniform r A) (h : A.Nonempty) : r ≤ order A := by
  obtain ⟨e,t⟩ := h
  exact (p t).symm.le.trans (card_le_card (edge_sub t))

lemma Uniform.strict (p : Uniform r A) (h : 2 ≤ #A) : r < order A := by
  by_contra! u
  have e := p.size.trans (Nat.choose_le_choose r u)
  rw [Nat.choose_self] at e
  omega

#print axioms submodular
#print axioms Uniform.size
#print axioms Uniform.strict
end Bounds766.Rank
