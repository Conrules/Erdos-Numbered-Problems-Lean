import ErdosGraph3.InducedCoreForest

/-!
# Searching from one end of an edge

Use a ball in the graph with the other end deleted.
Restore that end when counting degrees and testing local sparsity.
-/

noncomputable section
namespace Bounds614.Balls
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

open Bounds667.Growth (branch branch_head branch_sub branch_tail branch_step assemble fan_size)
variable {o : V} {W R : Finset V}

/-- The search starts at y, with the vertex o excluded from R. -/
def region (G : SimpleGraph V) (R : Finset V) (y : V) : ℕ → Finset V
  | 0 => {y}
  | l+1 => region G R y l ∪ (region G R y l).biUnion (near G R)

lemma nested (G : SimpleGraph V) (R : Finset V) (y : V) :
    Monotone (region G R y) := by
  apply monotone_nat_of_le_succ
  intro l
  rw [region]
  exact subset_union_left

lemma inside (h : y ∈ R) (G : SimpleGraph V) (l : ℕ) : region G R y l ⊆ R := by
  induction l with
  | zero => exact singleton_subset_iff.mpr h
  | succ l ih =>
    rw [region]
    exact union_subset ih (biUnion_subset.mpr fun _ _ _ j => (mem_near.mp j).1)

lemma advance (j : v ∈ region G (S.erase o) y l)
    (a : z ∈ S) (b : z ≠ o) (e : G.Adj v z) :
    z ∈ region G (S.erase o) y (l+1) := by
  rw [region]
  exact mem_union_right _ <| mem_biUnion.mpr ⟨v,j,mem_near.mpr ⟨mem_erase.mpr ⟨b,a⟩,e⟩⟩

def zone (G : SimpleGraph V) (S : Finset V) (o y : V) (m : ℕ) :=
  insert o (region G (S.erase o) y m)

lemma zone_sub (i : o ∈ S) (a : y ∈ S.erase o) (G : SimpleGraph V) (m : ℕ) :
    zone G S o y m ⊆ S := insert_subset i ((inside a G m).trans (erase_subset _ _))

lemma reaches (j : v ∈ region G (S.erase o) y l) (h : l ≤ m) :
    v ∈ zone G S o y m := mem_insert_of_mem (nested _ _ _ h j)

lemma full_degree (j : v ∈ region G (S.erase o) y l) (h : l+1 ≤ m) :
    deg G S v ≤ deg G (zone G S o y m) v := by
  apply card_le_card
  intro z i
  obtain ⟨a,e⟩ := mem_near.mp i
  refine mem_near.mpr ⟨?_,e⟩
  by_cases b : z = o
  · exact mem_insert.mpr (Or.inl b)
  exact reaches (advance j a b e) h

#print axioms zone_sub
#print axioms full_degree
end Bounds614.Balls
