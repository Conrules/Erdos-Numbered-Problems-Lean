import ErdosGraph3.InducedPairsPick

/-!
# Preserving the lower degree bound when removing the reservoir

Protect both neighbours of each degree-two vertex, and at least
two of the three designated neighbours elsewhere. Only the users
of reservoir vertices can create further adjacent weak pairs.
-/

noncomputable section
namespace Bounds614.Series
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
open Bounds614.Balls (region zone reaches zone_sub full_degree advance route
  fill unchanged join_back users use_iff light)

lemma after_removal (f : Floor G C 2) (s : Separated G C ∅)
    (a : 840*l ≤ #C) :
    ∃ X ⊆ C, #X = l ∧ Sees G C (C \ X) ∧
      ∃ W : Finset V, #W ≤ 9*l ∧ Separated G (C \ X) W := by
  have h := fun x (_i : x ∈ C) => chosen (G:=G) (S:=C) (x:=x)
    (min_le_right 3 (deg G C x))
  choose! P u v w using h
  have e : ∀ x ∈ C, #(P x) ≤ 3 := fun x i => (v x i).trans_le (min_le_left _ _)
  have q := available s e
  obtain ⟨X,b,j,t⟩ := pick e (l:=l) (b:=9)
    (A:=eligible G C ∩ light C P 9) (by omega) inter_subset_right
  have c := b.trans inter_subset_left
  have p := b.trans inter_subset_right
  let W := X.biUnion (users C P)
  have m : #W ≤ 9*l := by
    rw [mul_comm,← j]
    exact card_biUnion_le_card_mul _ _ _ (fun _ i => (mem_filter.mp (p i)).2)
  have r : ∀ x ∈ C, x ∉ W → min 3 (deg G C x) ≤ deg G (C \ X) x := by
    intro x i o
    rw [← v x i]
    refine contained ?_ (w x i)
    intro y hy
    exact mem_sdiff.mpr ⟨u x i hy,fun l' => o (mem_biUnion.mpr
      ⟨y,l',use_iff.mpr ⟨i,hy⟩⟩)⟩
  refine ⟨X,c.trans (eligible_sub _ _),j,?_,W,m,?_⟩
  · intro x i
    by_cases z : deg G C x ≤ 2
    · exact (f x i).trans (untouched c i z)
    have d : #(P x ∩ X) ≤ 1 := by
      apply card_le_one.mpr
      intro y p' z q'
      exact t x i y (mem_inter.mp p').1 z (mem_inter.mp q').1
        (mem_inter.mp p').2 (mem_inter.mp q').2
    have y := contained (sdiff_subset_sdiff (u x i) (Subset.refl X))
      (fun v r => w x i v (sdiff_subset r))
    have z' := card_sdiff_add_card_inter (P x) X
    rw [v x i] at z'
    omega
  intro x i o y i' o' g
  have := r x (sdiff_subset i) o
  have := r y (sdiff_subset i') o'
  have := s x (sdiff_subset i) (notMem_empty _) y (sdiff_subset i') (notMem_empty _) g
  have := f x (sdiff_subset i)
  have := f y (sdiff_subset i')
  omega

#print axioms after_removal
end Bounds614.Series
