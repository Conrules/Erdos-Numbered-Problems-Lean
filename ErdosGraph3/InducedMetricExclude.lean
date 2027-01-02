import ErdosGraph3.InducedMetricTransform

/-!
# Excluding triangles by the fourth length bound

Replacing a triangle of weight at least 2k and using the fourth bound
shows that the old total weight must be at least 11k/2.
-/

noncomputable section
namespace Bounds614.Metric
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Cycles
variable {w : Finset V → ℕ}

theorem no_triangle (p : Pairs F) (d : Dense F 4) (l : Lower w F k)
    (m : 2*mass w F < 11*k) (b : x ∉ nodes F)
    (u : T ⊆ nodes F) (c : #T = 3) : ¬ triangle T ⊆ F := by
  intro j
  let H := F \ triangle T
  have i : H ⊆ F := sdiff_subset
  have q : Disjoint H (triangle T) :=
    Finset.disjoint_left.mpr fun _ g => (mem_sdiff.mp g).2
  have r : x ∉ nodes H := fun g => b (nodes_sub i g)
  have y : x ∉ T := fun g => b (u g)
  have a := balanced p d l m j c
  have h := replace_lower l p a c j i q r y
  have e : Dense (H ∪ spokes x T) 3 := by
    obtain ⟨f,g⟩ := star_count r y (card_pos.mp (by omega))
    have := card_le_card (union_subset (nodes_sub i) u)
    have z : #H = #F-3 := by unfold H; rw [card_sdiff_of_subset j,tri_card,c]
    have := d.2
    exact ⟨card_pos.mp (by omega),by omega⟩
  have w' := Metric.rank_four (pair_union (p.sub i) (spoke_pairs y)) e h
  rw [mass_join _ (apart_spokes _ r),replace_old _ _ r,replace_new _ _ y,arm_total a c] at w'
  have s : mass w H + mass w (triangle T) = mass w F := sum_sdiff j
  have := l.dense p j (tri_dense c)
  omega

lemma small_dense (p : Pairs J) (d : Dense J 0) (u : #J < 4) :
    #(nodes J) = 3 ∧ triangle (nodes J) = J := by
  have b := d.2
  have v := min_nodes p d.1
  have c : #(nodes J) = 3 := by
    by_contra! a
    have t : J ⊆ (nodes J).powersetCard 2 :=
      fun _ j => mem_powersetCard.mpr ⟨in_nodes j,p _ j⟩
    have := card_le_card t
    rw [card_powersetCard,show #(nodes J) = 2 by omega,Nat.choose_self] at this
    omega
  have t : J ⊆ triangle (nodes J) := fun _ j => triangle_edge c (in_nodes j) (p _ j)
  exact ⟨c,(eq_of_subset_of_card_le t (by rw [tri_card];omega)).symm⟩

theorem free (p : Pairs F) (d : Dense F 4) (l : Lower w F k)
    (m : 2*mass w F < 11*k) (b : x ∉ nodes F) : Boundary.Free F := by
  intro J i r
  by_contra! q
  obtain ⟨c,v⟩ := small_dense (p.sub i) r q
  exact no_triangle p d l m b (nodes_sub i) c (by rw [v]; exact i)

#print axioms no_triangle
#print axioms small_dense
#print axioms free
end Bounds614.Metric
