import ErdosGraph3.InducedSquaresPair

/-!
# The matching and the opposite pairs

Each face has two pairs of opposite vertices. How the matching
transports these pairs determines the reduced graph.
-/

noncomputable section
namespace Bounds614.Squares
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

structure Link (G : SimpleGraph V) (A B : Finset V) (f : V → V) : Prop where
  target : ∀ x ∈ A, f x ∈ B
  join : ∀ x ∈ A, G.Adj x (f x)
  inj : Set.InjOn f A
  onto : A.image f = B

lemma matching (h : Cubic G (A ∪ B)) (d : Disjoint A B)
    (a : Face G A) (b : Face G B) : ∃ f, Link G A B f := by
  have t (x : V) : ∃ y : V, x ∈ A → y ∈ B ∧ G.Adj x y := by
    by_cases i : x ∈ A
    · obtain ⟨y,j⟩ := card_pos.mp (show 0 < #(near G B x) by
        change 0 < deg G B x
        rw [one_across h d a i]
        decide)
      exact ⟨y,fun _ => mem_near.mp j⟩
    exact ⟨x,fun j => (i j).elim⟩
  choose f u using t
  have l : Set.InjOn f A := by
    intro x i y j r
    have v : Cubic G (B ∪ A) := by rwa [union_comm]
    have e : #(near G A (f x)) = 1 := one_across v d.symm b (u _ i).1
    obtain ⟨z,w⟩ := card_eq_one.mp e
    have p : x ∈ near G A (f x) := mem_near.mpr ⟨i,(u _ i).2.symm⟩
    have q : y ∈ near G A (f x) := mem_near.mpr ⟨j,by rw [r]; exact (u _ j).2.symm⟩
    rw [w,mem_singleton] at p q
    exact p.trans q.symm
  refine ⟨f,fun x i => (u x i).1,fun x i => (u x i).2,l,
    eq_of_subset_of_card_le (image_subset_iff.mpr fun x i => (u x i).1) ?_⟩
  rw [card_image_iff.mpr l,a.card,b.card]

lemma opposite (a : Face G A) (i : x ∈ A) :
    ∃ y ∈ A, y ≠ x ∧ ¬G.Adj x y := by
  have t : ¬ A.erase x ⊆ near G A x := by
    intro r
    have v := card_le_card r
    have p : #(near G A x) = 2 := a.regular _ i
    rw [card_erase_of_mem i,a.card,p] at v
    omega
  obtain ⟨y,j,u⟩ := not_subset.mp t
  have ⟨e,l⟩ := mem_erase.mp j
  exact ⟨y,l,e,fun w => u (mem_near.mpr ⟨l,w⟩)⟩

lemma cross_face (a : Face G A) (i : x ∈ A) (j : y ∈ A) (u : y ≠ x)
    (v : ¬G.Adj x y) (l : z ∈ A) (p : z ≠ x) (q : z ≠ y) : G.Adj x z := by
  have t : near G A x ⊆ (A.erase x).erase y := by
    intro w d
    obtain ⟨e,m⟩ := mem_near.mp d
    exact mem_erase.mpr ⟨fun g => v (g ▸ m),mem_erase.mpr ⟨m.ne.symm,e⟩⟩
  have s := eq_of_subset_of_card_le t (by
    rw [card_erase_of_mem (mem_erase.mpr ⟨u,j⟩),card_erase_of_mem i,a.card]
    exact (a.regular x i).ge)
  apply (mem_near.mp (show z ∈ near G A x from ?_)).2
  rw [s]
  exact mem_erase.mpr ⟨q,mem_erase.mpr ⟨p,l⟩⟩

#print axioms matching
#print axioms opposite
#print axioms cross_face
end Bounds614.Squares
