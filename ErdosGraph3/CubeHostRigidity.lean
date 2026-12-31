import ErdosGraph3.CubeHostExact

/-!
# The block sizes at equality

With four or more off-diagonal neighbours per base point,
equality forces every ordinary pair and loop to be saturated
and every pair of distinct related triples to have exactly
seven edges. This determines the counts without singling
out one ordering of the triples.
-/

noncomputable section
namespace Bounds576.Host
open Finset SimpleGraph Bounds567.Cube Bounds766.EdgeCube
open scoped Classical

variable {V U : Type*} [Fintype V] {G : SimpleGraph V} {A B : Finset V}
  {f : V → U} {i j k l : U} {a b c x y z : V}

variable [Fintype U] {S : Finset U} {R : U → U → Prop}
  {n q d : ℕ}

theorem block_profile (min : ∀ i, 4 + mark R i i ≤ count R i)
    (sym : ∀ ⦃i j⦄, R i j → R j i) (H : Supported G f S R) (no : ¬Q3 ⊑ G)
    (opt : 4*(∑ i, count R i) + 4*(∑ i ∈ S, count R i) ≤
      2*G.edgeSet.ncard + bill R S) (i j : U) :
    block G f i j + cost R S i j = volume R S i j := by
  have a := no_weak min sym H no opt
  have p (x y : U) : block G f x y + cost R S x y ≤ volume R S x y := by
    simpa only [debit,credit,if_neg (a x),if_neg (a y),add_zero] using price H sym no x y
  have u := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => p x y
  have w : ∑ x, ∑ y, (block G f x y + cost R S x y) = ∑ x, ∑ y, volume R S x y := by
    refine le_antisymm u ?_
    simp only [sum_add_distrib,total_blocks,total_volume]
    exact opt
  have e := (sum_eq_sum_iff_of_le fun x _ => sum_le_sum (s := univ) fun y _ => p x y).mp
    w i (mem_univ _)
  exact (sum_eq_sum_iff_of_le fun y _ => p i y).mp e j (mem_univ _)

theorem rigid [LinearOrder S] (min : ∀ i, 4 + mark R i i ≤ count R i)
    (sym : ∀ ⦃i j⦄, R i j → R j i) (H : Supported G f S R) (no : ¬Q3 ⊑ G) :
    G.edgeSet.ncard = (filled S sym).edgeSet.ncard ↔
      ∀ i j, block G f i j + cost R S i j = volume R S i j := by
  constructor
  · intro h
    apply block_profile min sym H no
    rw [h,exact_size]
  intro t
  have u := sum_congr (s₁ := univ) rfl fun i _ =>
    sum_congr (s₁ := univ) rfl fun j _ => t i j
  simp only [sum_add_distrib,total_blocks,total_volume] at u
  change 2*G.edgeSet.ncard + bill R S = _ at u
  rw [← exact_size S sym] at u
  omega

#print axioms block_profile
#print axioms rigid
end Bounds576.Host
