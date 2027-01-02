import ErdosGraph3.InducedBoundaryTriangle

/-!
# Mantel equality on at most six vertices

The neighbours of a maximum-degree vertex form one part. Nine edges
force equality in the product bound and give a complete bipartite graph.
-/

noncomputable section
namespace Bounds614.Boundary
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Cycles
variable {α β γ : Tag V} {I J' K' : Finset (Tag V)}

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg)
open Bounds667.Growth (edge_mono)
open Bounds667 (to_pair handshake)

def Complete (G : SimpleGraph V) (A B : Finset V) :=
  ∀ x ∈ B, ∀ y ∈ A, G.Adj x y

structure Grid (G : SimpleGraph V) (A B : Finset V) : Prop where
  disj : Disjoint A B
  left : #A = 3
  right : #B = 3
  first : #(edges G A) = 0
  last : #(edges G B) = 0
  full : Complete G A B

lemma cross (G : SimpleGraph V) (d : Disjoint A B) (q : #(edges G A) = 0) :
    #(edges G (A ∪ B)) + #(edges G B) = ∑ x ∈ B, deg G (A ∪ B) x := by
  simp_rw [apart G d]
  rw [across G d,q,sum_add_distrib,handshake]
  omega

lemma complete_of_count (G : SimpleGraph V) (d : Disjoint A B) (q : #(edges G A) = 0)
    (w : #(edges G B) = 0) (t : #(edges G (A ∪ B)) = #B * #A) :
    Complete G A B := by
  have b (x) (_ : x ∈ B) : deg G A x ≤ #A := card_le_card (filter_subset _ _)
  have v : ∑ x ∈ B, deg G A x = ∑ _x ∈ B, #A := by
    rw [across G d,q,w] at t
    rw [sum_const,smul_eq_mul]
    omega
  intro x i y j
  have r : deg G A x = #A := (sum_eq_sum_iff_of_le b).mp v _ i
  have h : near G A x = A := eq_of_subset_of_card_le (filter_subset _ _) r.ge
  exact (mem_near.mp (show y ∈ near G A x by rwa [h])).2

lemma product_six (a b : ℕ) (u : a+b ≤ 6) (t : 9 ≤ b*a) :
    a = 3 ∧ b = 3 := by
  have w : a ≤ 6 := by omega
  interval_cases a <;> omega

theorem grid (h : Free (edges G S)) (u : #S ≤ 6) (t : #(edges G S) = 9) :
    ∃ A B, A ∪ B = S ∧ Grid G A B := by
  have i : S.Nonempty := by
    have e := min_nodes (Pairs.graph G S) (card_pos.mp (by omega))
    have := card_le_card (graph_nodes G S)
    exact card_pos.mp (by omega)
  obtain ⟨x,j,v⟩ := exists_max_image S (deg G S) i
  let A := near G S x
  let B := S \ A
  have l : A ⊆ S := filter_subset _ _
  have a : A ∪ B = S := union_sdiff_of_subset l
  have d : Disjoint A B := Finset.disjoint_left.mpr fun _ b c => (mem_sdiff.mp c).2 b
  have q := independent h j
  have b := cross G d q
  rw [a,t] at b
  have p := sum_le_sum fun y (c : y ∈ B) => v y (mem_sdiff.mp c).1
  rw [sum_const,smul_eq_mul] at p
  change _ ≤ #B * #A at p
  have z := card_union_of_disjoint d
  rw [a] at z
  obtain ⟨f,g⟩ := product_six #A #B (by omega) (by omega)
  rw [f,g] at p
  have m : #(edges G B) = 0 := by omega
  exact ⟨A,B,a,d,f,g,q,m,complete_of_count G d q m (by rw [a,t,f,g])⟩

#print axioms cross
#print axioms complete_of_count
#print axioms product_six
#print axioms grid
end Bounds614.Boundary
