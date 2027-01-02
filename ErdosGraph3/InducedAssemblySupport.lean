import ErdosGraph3.InducedAssemblyLeaves

/-!
# A single contact in each part

Minimum degree two forces at least three selected vertices on the clique side
if it is used at all. The exterior must span at least as many edges as vertices.
-/

noncomputable section
namespace Bounds614.Assembly
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

variable {F : SimpleGraph U} {P Q R : Finset U} {a' b' : U}

/-- The bridge can contribute one unit at its endpoint z. -/
def Supported (G : SimpleGraph V) (Y : Finset V) (z : V) :=
  ∀ x ∈ Y, 2 ≤ (if x = z then 1 else 0) + deg G Y x

def Exterior (G : SimpleGraph V) (S : Finset V) (z : V) (k : ℕ) :=
  ∀ ⦃Y⦄, Y ⊆ S → Y.Nonempty → Supported G Y z → k ≤ #Y ∧ #Y ≠ k+2

lemma Supported.dense (h : Supported G Y z) : #Y ≤ #(edges G Y) := by
  have a : (∑ x ∈ Y, (if x = z then 1 else 0 : ℕ)) ≤ 1 := by
    by_cases i : z ∈ Y <;> simp [i]
  have b := sum_le_sum h
  rw [sum_const,smul_eq_mul,sum_add_distrib,handshake] at b
  omega

lemma supported_right (h : Bounds667.Growth.Floor (link ⊤ G {a'} z) (P.disjSum Y) 2) :
    Supported G Y z := by
  intro x i
  have b := h _ (inr_mem_disjSum.mpr i)
  rw [right_deg] at b
  have q : #(P ∩ {a'}) ≤ 1 := (card_le_card inter_subset_right).trans (by simp)
  by_cases v : x = z <;> simp [v] at b ⊢ <;> omega

lemma three_left (h : Bounds667.Growth.Floor (link ⊤ G {a'} z) (P.disjSum Y) 2)
    (e : P.Nonempty) : 3 ≤ #P := by
  have q (a) (i : a ∈ P) :
      2 ≤ deg (⊤ : SimpleGraph U) P a + if a ∈ ({a'} : Finset U) ∧ z ∈ Y then 1 else 0 := by
    rw [←left_deg (G:=G)]
    exact h _ (inl_mem_disjSum.mpr i)
  obtain ⟨x,i⟩ := e
  have m := q x i
  have := full_deg i
  have n : 2 ≤ #P := by split at m <;> omega
  have b : ¬ P ⊆ {a'} := fun v => by have := card_le_card v; simp at this; omega
  obtain ⟨a,j,v⟩ := not_subset.mp b
  have r := q a j
  rw [if_neg (fun w => v w.1)] at r
  have := full_deg j
  omega

#print axioms Supported.dense
#print axioms supported_right
#print axioms three_left
end Bounds614.Assembly
