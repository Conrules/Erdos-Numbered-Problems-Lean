import ErdosGraph3.InducedCoverFace

/-!
# The four edges leaving a square

Two opposite vertices of the square cannot share an exterior
neighbour because this would give identical neighbourhoods.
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

lemma unique_mate (p : deg G B x ≤ 1) (i : y ∈ B) (j : z ∈ B)
    (u : G.Adj x y) (v : G.Adj x z) : y = z := by
  by_contra h
  have l := contained (G:=G) (x:=x) (insert_subset i (singleton_subset_iff.mpr j))
    (by intro a g; simp only [mem_insert,mem_singleton] at g;rcases g with rfl|rfl <;> assumption)
  rw [card_pair h] at l
  omega

lemma match_sets (a : ∀ x ∈ A, deg G B x = 1) (b : ∀ y ∈ B, deg G A y = 1)
    (r : #A = #B) : ∃ f, Link G A B f := by
  have t (x : V) : ∃ y : V, x ∈ A → y ∈ B ∧ G.Adj x y := by
    by_cases i : x ∈ A
    · obtain ⟨y,j⟩ := card_pos.mp (show 0 < #(near G B x) by
        change 0 < deg G B x
        rw [a x i]; decide)
      exact ⟨y,fun _ => mem_near.mp j⟩
    exact ⟨x,fun j => (i j).elim⟩
  choose f u using t
  have l : Set.InjOn f A := by
    intro x i y j e
    exact unique_mate (b _ (u x i).1).le i j (u _ i).2.symm
      (by rw [e]; exact (u _ j).2.symm)
  refine ⟨f,fun x i => (u x i).1,fun x i => (u x i).2,l,
    eq_of_subset_of_card_le (image_subset_iff.mpr fun x i => (u x i).1) ?_⟩
  rw [card_image_iff.mpr l,r]

lemma outside_mate (g : Ten G (A ∪ B)) (d : Disjoint A B) (a : Face G A)
    (h : z ∈ B) (i : x ∈ A) (j : y ∈ A) (l : G.Adj z x) (r : G.Adj z y) : x = y := by
  by_contra b
  have s : ¬G.Adj x y := g.non_triangle (mem_union_right _ h)
    (mem_union_left _ i) (mem_union_left _ j) l r
  have u : z ∉ near G A x := fun t => Finset.disjoint_left.mp d (mem_near.mp t).1 h
  have v : #(near G A x) = 2 := a.regular _ i
  have t : insert z (near G A x) ⊆ near G (A ∪ B) x :=
    insert_subset (mem_near.mpr ⟨mem_union_right _ h,l.symm⟩) fun _ m =>
      mem_near.mpr ⟨mem_union_left _ (mem_near.mp m).1,(mem_near.mp m).2⟩
  refine b (twin_test g (mem_union_left _ i) (mem_union_left _ j)
    (by rw [card_insert_of_notMem u,v]) t
    (insert_subset (mem_near.mpr ⟨mem_union_right _ h,r.symm⟩) ?_))
  intro w m
  obtain ⟨p,q⟩ := mem_near.mp m
  exact mem_near.mpr ⟨mem_union_left _ p,
    Squares.cross_face a j i b (fun e => s e.symm) p
      (fun e => s (e ▸ q)) q.ne.symm⟩

lemma at_most_one (g : Ten G (A ∪ B)) (d : Disjoint A B) (a : Face G A)
    (h : z ∈ B) : deg G A z ≤ 1 := by
  by_contra! b
  obtain ⟨x,i,y,j,v⟩ := one_lt_card.mp (show 1 < #(near G A z) from b)
  exact v (outside_mate g d a h (mem_near.mp i).1 (mem_near.mp j).1
    (mem_near.mp i).2 (mem_near.mp j).2)

#print axioms unique_mate
#print axioms match_sets
#print axioms outside_mate
#print axioms at_most_one
end Bounds614.Packing
