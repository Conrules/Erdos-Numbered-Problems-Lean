import ErdosGraph3.CubeMinusEdgePattern

/-!
# Counting ordered incidences between finite sets

The two sets may overlap. We will use the same counts
for induced subgraphs, links and weighted walks.
-/

noncomputable section
namespace Bounds766.EdgeCube
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {x y z u v w a b c d i j k l p q r s : V} {A B S T U : Finset V}

variable [Fintype V]

def into (G : SimpleGraph V) (x : V) (S : Finset V) := ns G x ∩ S

@[simp] lemma mem_into : y ∈ into G x S ↔ G.Adj x y ∧ y ∈ S := by simp [into]

def arcs (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  ∑ x ∈ A, #(into G x B)

lemma into_sum (G : SimpleGraph V) (x : V) (S : Finset V) :
    #(into G x S) = ∑ y ∈ S, if G.Adj x y then 1 else 0 := by
  have e : into G x S = S.filter (G.Adj x) := by ext; simp [and_comm]
  rw [e,card_filter]

lemma arcs_flip (G : SimpleGraph V) (A B : Finset V) : arcs G A B = arcs G B A := by
  simp only [arcs,into_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [adj_comm]

lemma arcs_mono (G : SimpleGraph V) (s : S ⊆ A) (t : T ⊆ B) : arcs G S T ≤ arcs G A B := by
  unfold arcs
  exact (sum_le_sum (s := S) fun x _ => card_le_card (show into G x T ⊆ into G x B from fun _ r =>
    mem_into.mpr ⟨(mem_into.mp r).1,t (mem_into.mp r).2⟩)).trans
    (sum_le_sum_of_subset s)

lemma arcs_erase (G : SimpleGraph V) (B : Finset V) (h : a ∈ A) :
    arcs G (A.erase a) B + #(into G a B) = arcs G A B :=
  sum_erase_add _ _ h

lemma arcs_cover (G : SimpleGraph V) (B : Finset V) (h : A ⊆ S ∪ T) :
    arcs G A B ≤ arcs G S B + arcs G T B := by
  have r := arcs_mono G h (Subset.refl B)
  have u : arcs G (S ∪ T) B + arcs G (S ∩ T) B = arcs G S B + arcs G T B :=
    sum_union_inter
  unfold arcs at *
  omega

lemma arcs_bound {m : ℕ} (h : ∀ a ∈ A, #(into G a B) ≤ m) : arcs G A B ≤ #A*m := by
  have q := sum_le_sum (s := A) h
  rwa [sum_const,smul_eq_mul] at q

lemma into_mono (G : SimpleGraph V) (x : V) (h : S ⊆ T) :
    #(into G x S) ≤ #(into G x T) :=
  card_le_card fun _ r => mem_into.mpr ⟨(mem_into.mp r).1,h (mem_into.mp r).2⟩

lemma into_le (G : SimpleGraph V) (x : V) (S : Finset V) :
    #(into G x S) ≤ #S := card_le_card inter_subset_right

lemma into_degree (G : SimpleGraph V) (x : V) (S : Finset V) :
    #(into G x S) ≤ D G x := card_le_card inter_subset_left

lemma arcs_all (G : SimpleGraph V) : arcs G univ univ = 2*G.edgeSet.ncard := by
  simpa only [arcs,into,inter_univ,D] using total_degree G

#print axioms arcs_flip
#print axioms arcs_mono
#print axioms arcs_cover
#print axioms arcs_all
end Bounds766.EdgeCube
