import ErdosGraph3.StarCubicBalance

/-!
# No component takes more than half the neighbours

Each neighbour has a unique partner on a triangle. No two
partners can lie in the same part. Counting between two parts
also gives an integer restriction on their directed degrees.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

namespace Lift
open Matrix

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {i j k : V} {n : ℕ}


def toCell (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :=
  #(cell G j ∩ G.neighborFinset i)

lemma pos (e : G.Adj i j) : 0 < toCell G i j :=
  card_pos.mpr ⟨j,mem_inter.mpr ⟨self G j,(G.mem_neighborFinset _ _).mpr e⟩⟩

variable (h : Near G 19 3)
include h

lemma double (i j : V) :
    #(cell G i) * toCell G i j = #(cell G j) * toCell G j i := by
  have r := balance h i j
  rw [hit_card,hit_card] at r
  unfold toCell
  exact_mod_cast r

theorem ten (i j : V) : toCell G i j ≤ 10 := by
  let S := cell G j ∩ G.neighborFinset i
  let T := G.neighborFinset i
  have t : #T = 20 := (card_neighborFinset_eq_degree ..).trans (h.red i)
  have a : ∀ x ∈ S, ∃ z, G.Adj i z ∧ G.Adj x z :=
    fun x u => EvenDegree.every_edge h ((G.mem_neighborFinset _ _).mp (mem_inter.mp u).2)
  let _ : Nonempty V := ⟨i⟩
  choose! f r q using a
  have b : #S ≤ #(T \ S) := by
    apply card_le_card_of_injOn f
    · intro x u
      refine mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr (r x u),?_⟩
      intro v
      exact separated h (q x u) ((in_cell.mp (mem_inter.mp u).1).symm.trans
        (in_cell.mp (mem_inter.mp v).1))
    intro x u y v e
    have w : G.Adj y (f x) := e.symm ▸ q y v
    exact h.thin (r x u).ne ((G.mem_neighborFinset _ _).mp (mem_inter.mp u).2)
      (q x u).symm ((G.mem_neighborFinset _ _).mp (mem_inter.mp v).2) w.symm
  rw [card_sdiff_of_subset (show S ⊆ T from inter_subset_right),t] at b
  change #S ≤ 10
  omega

theorem local_bound (u : i ∉ cell G j) :
    8 * toCell G i j * toCell G j i + 2 * (#(cell G i) + #(cell G j)) ≤
      128 + #(cell G i) * toCell G i j := by
  have v := pair_bound h u
  have w := balance h i j
  have a : 8 * hit G (cell G j) i * hit G (cell G i) j +
      2 * (#(cell G i) + #(cell G j):ℝ) ≤
      128 + #(cell G i) * hit G (cell G j) i := by
    apply le_of_mul_le_mul_left _ (cell_pos G j)
    linarith only [v,congrArg (fun z => z * hit G (cell G j) i) w]
  rw [hit_card,hit_card] at a
  unfold toCell
  exact_mod_cast a
end Lift

#print axioms Lift.double
#print axioms Lift.ten
#print axioms Lift.local_bound
end Bounds552.Cubic
