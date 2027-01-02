import ErdosGraph3.InducedCoreBase

/-!
# Induced degree counts and cuts

Keep the ambient type fixed throughout deletions and contractions.
-/

noncomputable section
namespace Bounds614
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

lemma mono (G : SimpleGraph V) (e : A ⊆ B) (x : V) : deg G A x ≤ deg G B x :=
  card_le_card fun _ h => mem_near.mpr ⟨e (mem_near.mp h).1,(mem_near.mp h).2⟩

lemma apart (G : SimpleGraph V) (d : Disjoint A B) (x : V) :
    deg G (A ∪ B) x = deg G A x + deg G B x := by
  simp only [deg,near,filter_union]
  exact card_union_of_disjoint (d.mono (filter_subset _ _) (filter_subset _ _))

lemma transpose (G : SimpleGraph V) (A B : Finset V) :
    ∑ x ∈ A, deg G B x = ∑ x ∈ B, deg G A x := by
  simp only [deg,near,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    if_congr (G.adj_comm _ _) rfl rfl

lemma across (G : SimpleGraph V) (d : Disjoint A B) :
    #(edges G (A ∪ B)) =
      #(edges G A)+#(edges G B)+ ∑ x ∈ B, deg G A x := by
  have e := handshake G (A ∪ B)
  simp_rw [sum_union d,apart G d,sum_add_distrib,handshake,transpose G A B] at e
  omega

lemma capacity (G : SimpleGraph V) (A : Finset V) :
    #(edges G A) ≤ (#A).choose 2 := by have := Bounds667.split G A; omega

lemma chosen (e : a ≤ deg G S x) :
    ∃ T ⊆ S, #T = a ∧ ∀ y ∈ T, G.Adj x y := by
  obtain ⟨T,v,w⟩ := exists_subset_card_eq (s:=near G S x) e
  exact ⟨T,fun _ t => (mem_near.mp (v t)).1,w,fun _ t => (mem_near.mp (v t)).2⟩

lemma contained (v : A ⊆ S) (w : ∀ y ∈ A, G.Adj x y) :
    #A ≤ deg G S x := card_le_card fun _ i => mem_near.mpr ⟨v i,w _ i⟩

#print axioms apart
#print axioms across
#print axioms capacity
#print axioms chosen
end Bounds614
