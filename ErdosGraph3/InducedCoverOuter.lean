import ErdosGraph3.InducedCoverBranches

/-!
# Perfect matchings between the three pairs

Each second neighbour needs two other neighbours in the outer
set. It can see at most one member of each other pair.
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

lemma common_one (g : Ten G S) (n : ¬Square G S) (i : x ∈ S)
    (j : y ∈ S) (d : x ≠ y) (h : T ⊆ near G S x) : deg G T y ≤ 1 := by
  exact shared g n i j d ((show near G T y ⊆ T from filter_subset _ _).trans h)
    (fun z e => mem_near.mpr ⟨(mem_near.mp (h (mem_near.mp e).1)).1,(mem_near.mp e).2⟩)

lemma outer_deg (g : Ten G S) (n : ¬Square G S) (i : x ∈ S)
    (j : y ∈ outer G S x) : 2 ≤ deg G (outer G S x) y := by
  let T := insert x (near G S x)
  obtain ⟨a,b⟩ := mem_sdiff.mp j
  have u : y ≠ x := fun v => b (mem_insert.mpr (Or.inl v))
  have h : ¬ G.Adj y x := fun v => b (mem_insert.mpr (Or.inr (mem_near.mpr ⟨a,v.symm⟩)))
  have t : T ⊆ S := insert_subset i (filter_subset _ _)
  have d : Disjoint (S \ T) T :=
    Finset.disjoint_left.mpr fun _ l => (mem_sdiff.mp l).2
  have w := apart G d y
  rw [sdiff_union_of_subset t,g.deg3 _ a] at w
  have e : near G T y = near G (near G S x) y := by
    ext v
    simp only [T,mem_near,mem_insert]
    grind
  have l : deg G T y ≤ 1 := by
    rw [deg,e]
    exact common_one g n i a u.symm (Subset.refl _)
  change 2 ≤ deg G (S \ T) y
  omega

lemma other_child (g : Ten G S) (n : ¬Square G S)
    (j : a ∈ near G S x) (l : y ∈ outer G S x) :
    deg G (children G S x a) y ≤ 1 :=
  common_one g n (mem_near.mp j).1 (mem_sdiff.mp l).1
    (fun h => (mem_sdiff.mp l).2 (mem_insert.mpr (Or.inr (h ▸ j)))) (erase_subset _ _)

lemma branch_match (g : Ten G S) (n : ¬Square G S) (i : x ∈ S)
    (j : a ∈ near G S x) (l : b ∈ near G S x) (p : c ∈ near G S x)
    (d : a ≠ b) (e : a ≠ c) (q : b ≠ c) :
    ∀ y ∈ children G S x a, deg G (children G S x b) y = 1 := by
  intro y h
  have w := child_sub g i j h
  have t := outer_deg g n i w
  have u := different g n i j l d
  have v := different g n i j p e
  have r := different g n i l p q
  have a' : deg G (children G S x a) y = 0 := Nat.eq_zero_of_le_zero
    ((mono G (erase_subset x (near G S a)) y).trans
      (empty_inside g (Subset.refl _) (mem_near.mp j).1 (mem_erase.mp h).2).le)
  rw [←three_pairs g n i j l p d e q,apart G (Finset.disjoint_union_left.mpr ⟨v,r⟩),
    apart G u,a'] at t
  have := other_child g n l w
  have := other_child g n p w
  omega

#print axioms common_one
#print axioms outer_deg
#print axioms other_child
#print axioms branch_match
end Bounds614.Packing
