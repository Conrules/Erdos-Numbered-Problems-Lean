import ErdosGraph3.InducedCoverSquare

/-!
# The second neighbours in the absence of squares

Every point at distance two is reached from exactly one of the
three neighbours of the root. The three pairs account for all
six remaining vertices.
-/

noncomputable section
namespace Bounds614.Packing
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Cycles
variable {w : Finset V → ℕ}

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg)
open Bounds667 (star_card handshake to_pair)
open Bounds667.Growth (Floor)

open Bounds614.Metric

variable {U W R' : Finset V} {u v : V}

open Six

open Squares (Face Link List4)

variable {a b c : V}

def outer (G : SimpleGraph V) (S : Finset V) (x : V) := S \ insert x (near G S x)

def children (G : SimpleGraph V) (S : Finset V) (x a : V) := (near G S a).erase x

lemma outer_size (g : Ten G S) (i : x ∈ S) : #(outer G S x) = 6 := by
  have h : x ∉ near G S x := fun t => (mem_near.mp t).2.ne rfl
  have v : #(near G S x) = 3 := g.deg3 _ i
  rw [outer,card_sdiff_of_subset (insert_subset i (show near G S x ⊆ S from filter_subset _ _)),
    card_insert_of_notMem h,v,g.size]

lemma parent (h : y ∈ children G S x a) : y ∈ S ∧ G.Adj a y :=
  mem_near.mp (mem_erase.mp h).2

lemma child_count (g : Ten G S) (i : x ∈ S) (j : a ∈ near G S x) :
    #(children G S x a) = 2 := by
  obtain ⟨m,r⟩ := mem_near.mp j
  have h : #(near G S a) = 3 := g.deg3 _ m
  rw [children,card_erase_of_mem (mem_near.mpr ⟨i,r.symm⟩),h]

lemma child_sub (g : Ten G S) (i : x ∈ S) (j : a ∈ near G S x) :
    children G S x a ⊆ outer G S x := by
  intro y h
  obtain ⟨l,p⟩ := parent h
  obtain ⟨v,r⟩ := mem_near.mp j
  refine mem_sdiff.mpr ⟨l,fun b => ?_⟩
  have e := (mem_insert.mp b).resolve_left (mem_erase.mp h).1
  exact g.non_triangle i v l r (mem_near.mp e).2 p

lemma different (g : Ten G S) (n : ¬Square G S) (i : x ∈ S)
    (j : a ∈ near G S x) (l : b ∈ near G S x) (d : a ≠ b) :
    Disjoint (children G S x a) (children G S x b) := by
  apply Finset.disjoint_left.mpr
  intro y h e
  obtain ⟨u,f⟩ := mem_near.mp j
  obtain ⟨v,p⟩ := mem_near.mp l
  have t := shared g n u v d
    (insert_subset (mem_erase.mp h).2 (singleton_subset_iff.mpr (mem_near.mpr ⟨i,f.symm⟩)))
    (insert_subset (mem_erase.mp e).2 (singleton_subset_iff.mpr (mem_near.mpr ⟨i,p.symm⟩)))
  rw [card_pair (mem_erase.mp h).1] at t
  omega

lemma three_pairs (g : Ten G S) (n : ¬Square G S) (i : x ∈ S)
    (j : a ∈ near G S x) (l : b ∈ near G S x) (p : c ∈ near G S x)
    (d : a ≠ b) (e : a ≠ c) (q : b ≠ c) :
    children G S x a ∪ children G S x b ∪ children G S x c = outer G S x := by
  refine eq_of_subset_of_card_le (union_subset (union_subset (child_sub g i j)
    (child_sub g i l)) (child_sub g i p)) ?_
  have h := different g n i j l d
  have u := different g n i j p e
  have v := different g n i l p q
  rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨u,v⟩),
    card_union_of_disjoint h,child_count g i j,child_count g i l,child_count g i p,
    outer_size g i]

#print axioms outer_size
#print axioms child_count
#print axioms child_sub
#print axioms different
#print axioms three_pairs
end Bounds614.Packing
