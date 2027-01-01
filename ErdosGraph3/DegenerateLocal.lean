import ErdosGraph3.DegenerateTogether
import ErdosGraph3.ColexBoundary

/-!
# Counting edges one new vertex at a time

Work with the number of edges in the induced graph on
a finite set. On inserting a vertex this number increases
by its degree into the old set.
-/

noncomputable section
namespace Bounds545.Sparse
open Finset SimpleGraph Bounds567 Bounds545.Forest RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {i k m n f s z a b d h r t N : ℕ} {e : V → W}


def edges (G : SimpleGraph V) (A : Finset V) :=
  (G.induce (A : Set V)).edgeSet.ncard

lemma twice (G : SimpleGraph V) (A : Finset V) :
    ∑ y ∈ A, deg G A y = 2*edges G A := by
  have u : #(G.induce (A : Set V)).edgeFinset = edges G A :=
    (G.induce (A : Set V)).edgeFinset_card.trans Nat.card_eq_fintype_card.symm
  rw [←u]
  exact Bounds87.induced_sum G A

lemma edges_mono (G : SimpleGraph V) (i : A ⊆ B) : edges G A ≤ edges G B := by
  have a : ∑ x ∈ A, deg G A x ≤ ∑ x ∈ B, deg G B x :=
    (sum_le_sum fun x _ => deg_mono G i x).trans (sum_le_sum_of_subset i)
  rw [twice,twice] at a
  omega

lemma increase (G : SimpleGraph V) (b : x ∉ A) (y : V) :
    deg G (insert x A) y = deg G A y + if G.Adj x y then 1 else 0 := by
  unfold deg Bounds567.near
  rw [filter_insert]
  by_cases p : G.Adj x y
  · simp only [if_pos p,if_pos p.symm,card_insert_of_notMem
      (show x ∉ A.filter (G.Adj y) from fun i => b (mem_filter.mp i).1)]
  simp only [if_neg p,if_neg (mt Adj.symm p),add_zero]

lemma add_edges (G : SimpleGraph V) (b : x ∉ A) :
    edges G (insert x A) = edges G A + deg G A x := by
  have a := twice G (insert x A)
  rw [sum_insert b] at a
  simp_rw [increase G b] at a
  have c : (∑ y ∈ A, if G.Adj x y then 1 else 0 : ℕ) = deg G A x := by
    simp only [deg,Bounds567.near,card_filter]
  rw [sum_add_distrib,twice,c,if_neg (G.irrefl (v := x))] at a
  omega

#print axioms twice
#print axioms edges_mono
#print axioms increase
#print axioms add_edges
end Bounds545.Sparse
