import ErdosGraph3.InducedBallRegion

/-!
# Counting branches with degree-two exceptions

Reuse the local disjointness lemmas from Problem 667.
A branch can lose a factor of two for each exceptional vertex in it.
-/

noncomputable section
namespace Bounds614.Balls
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

/-- A branch has two forward choices except at marked vertices.
A marked vertex is charged at most once along a path. -/
lemma combine (s : Sparse G B p) (l : 2*(k+1) ≤ p)
    (i : u ∈ B) (j : v ∈ B) (e : G.Adj u v)
    (f : 2 ≤ deg G B v) (g : v ∉ W → 3 ≤ deg G B v)
    (h : ∀ z ∈ (near G B v).erase u,
      2^(k-#(branch G B k v z ∩ W)) ≤ #(branch G B k v z)) :
    2^(k+1-#(branch G B (k+1) u v ∩ W)) ≤ #(branch G B (k+1) u v) := by
  let H := branch G B (k+1) u v
  let D := (near G B v).erase u
  have a : ∀ z ∈ D, branch G B k v z ⊆ H :=
    fun _ r => branch_step s (by omega) e j r
  have b : #D + 1 = deg G B v := fan_size i e
  have c : v ∈ H := branch_head j e _
  change 2^(k+1-#(H ∩ W)) ≤ #H
  by_cases m : v ∈ W
  · obtain ⟨z,r⟩ := card_pos.mp (show 0 < #D by omega)
    have t : insert v (branch G B k v z ∩ W) ⊆ H ∩ W :=
      insert_subset (mem_inter.mpr ⟨c,m⟩) (inter_subset_inter (a z r) (Subset.refl _))
    have w := card_le_card t
    rw [card_insert_of_notMem (fun q => branch_tail G B k v z (mem_inter.mp q).1)] at w
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans
      ((h z r).trans (card_le_card (a z r)))
  have w := assemble s l j (erase_subset u _) c a
  have t : #D * 2^(k-#(H ∩ W)) ≤ ∑ z ∈ D, #(branch G B k v z) := by
    rw [← smul_eq_mul,← sum_const]
    refine sum_le_sum fun z r => ?_
    have y := card_le_card (inter_subset_inter (a z r) (Subset.refl W))
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans (h z r)
  have d : 2 ≤ #D := by have := g m; omega
  calc
    _ ≤ 2^(k-#(H ∩ W)+1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2 * 2^(k-#(H ∩ W)) := pow_succ' _ _
    _ ≤ _ := ((Nat.mul_le_mul_right _ d).trans t).trans ((Nat.le_add_left _ _).trans w)

#print axioms combine
end Bounds614.Balls
