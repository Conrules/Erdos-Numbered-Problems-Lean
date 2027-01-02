import ErdosGraph3.InducedCoverOuter

/-!
# The remaining graph is the Petersen graph

Choose one vertex and its three neighbours. Match the first
pair of second neighbours to the other two pairs. The final
matching is forced by the absence of triangles.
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

variable {a b c : V} {f h : V → V}

lemma crossing (g : Ten G S) (p : A ⊆ S) (q : B ⊆ S) (r : C ⊆ S)
    (d : A = {y,z}) (l : Link G A B f) (v : Link G A C h)
    (o : ∀ i ∈ B, deg G C i = 1) : G.Adj (f y) (h z) := by
  have i : y ∈ A := by rw [d];simp
  have j := l.target _ i
  obtain ⟨m,e⟩ := card_pos.mp (show 0 < #(near G C (f y)) by
    change 0 < deg G C (f y);rw [o _ j];decide)
  obtain ⟨u,w⟩ := mem_near.mp e
  rw [←v.onto,d,image_insert,image_singleton,mem_insert,mem_singleton] at u
  rcases u with rfl|rfl
  · exact (g.non_triangle (p i) (q j) (r (v.target _ i)) (l.join _ i) (v.join _ i) w).elim
  exact w

def tree (x a b c y z : V) (f h : V → V) : Fin 10 → V :=
  ![x,a,b,c,y,z,f y,f z,h y,h z]

lemma fill (i : x ∈ S) (v : near G S x = {a,b,c}) (p : A ∪ B ∪ C = outer G S x)
    (d : A = {y,z}) (l : Link G A B f) (t : Link G A C h) :
    S ⊆ univ.image (tree x a b c y z f h) := by
  have j : insert x (near G S x) ⊆ S := insert_subset i (filter_subset _ _)
  have e : S = insert x (near G S x) ∪ outer G S x := (union_sdiff_of_subset j).symm
  have w : (univ : Finset (Fin 10)) = {0,1,2,3,4,5,6,7,8,9} := by decide
  rw [e,←p,←l.onto,←t.onto,v,d,w]
  intro u
  simp only [image_insert,image_singleton,mem_union,mem_insert,mem_singleton]
  change _ → u = x ∨ u = a ∨ u = b ∨ u = c ∨ u = y ∨ u = z ∨ u = f y ∨ u = f z ∨
    u = h y ∨ u = h z
  tauto

theorem tree_case (g : Ten G S) (n : ¬Square G S) : Present G S := by
  obtain ⟨x,i⟩ := card_pos.mp (show 0 < #S by rw [g.size]; decide)
  obtain ⟨a,b,c,d,e,q,v⟩ := card_eq_three.mp (show #(near G S x) = 3 from g.deg3 x i)
  have j : a ∈ near G S x := by rw [v];simp
  have l : b ∈ near G S x := by rw [v];simp
  have p : c ∈ near G S x := by rw [v];simp
  have t := three_pairs g n i j l p d e q
  have h := child_count g i j
  obtain ⟨y,z,_,r⟩ := card_eq_two.mp h
  have s : y ∈ children G S x a := by rw [r];simp
  have w : z ∈ children G S x a := by rw [r];simp
  obtain ⟨f,m⟩ := match_sets (branch_match g n i j l p d e q)
    (branch_match g n i l j p d.symm q e) (h.trans (child_count g i l).symm)
  obtain ⟨h',o⟩ := match_sets (branch_match g n i j p l e d q.symm)
    (branch_match g n i p j l e.symm q.symm d) (h.trans (child_count g i p).symm)
  obtain ⟨u,a'⟩ := covered g.size (fill i v t r m o)
  have y' := branch_match g n i l p j q d.symm e.symm
  have b' : children G S x a ⊆ S := fun _ t => (parent t).1
  have c' : children G S x b ⊆ S := fun _ t => (parent t).1
  have d' : children G S x c ⊆ S := fun _ t => (parent t).1
  refine ⟨_,u,a',Or.inr ?_⟩
  exact ⟨(mem_near.mp j).2,(mem_near.mp l).2,(mem_near.mp p).2,
    (parent s).2,(parent w).2,(parent (m.target _ s)).2,(parent (m.target _ w)).2,
    (parent (o.target _ s)).2,(parent (o.target _ w)).2,
    m.join _ s,m.join _ w,o.join _ s,o.join _ w,
    crossing g b' c' d' r m o y',crossing g b' c' d' (r.trans (pair_comm _ _)) m o y'⟩

#print axioms crossing
#print axioms fill
#print axioms tree_case
end Bounds614.Packing
