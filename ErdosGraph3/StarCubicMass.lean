import ErdosGraph3.StarCubicBlock

/-!
# Only complete components contribute to the second mixed trace

The trace of AD² is bounded by twice the number of vertices
lying in four-vertex components of D. Here A is the red
adjacency matrix and D the defect matrix.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}

def solids (G : SimpleGraph V) := univ.filter (Solid G)

namespace Frame
variable (h : Frame G m)

include h

lemma first_trace : first G = (Fintype.card V : ℝ) := by
  rw [first_eq]
  simp [h.count]

lemma second_point (x : V) :
    inside G (rest G x) ≤ if Solid G x then 2 else 0 := by
  split
  · refine (inside_easy _ _).trans ?_
    rw [h.links]
    norm_num
  next n =>
    apply le_of_eq
    apply sum_eq_zero
    intro a i
    apply sum_eq_zero
    intro c j
    have w : ¬ G.Adj a c := fun u =>
      n (h.solid (link_iff.mp i).symm (link_iff.mp j) u)
    simp [M,w]

lemma second_trace : second G ≤ 2*(#(solids G):ℝ) := by
  rw [second_eq]
  have g := sum_le_sum (s := univ) (fun x _ => h.second_point x)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm] at g
  exact g

lemma second_weak : second G ≤ 2*(Fintype.card V:ℝ) :=
  h.second_trace.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ _))
    (by norm_num))
end Frame
#print axioms Frame.first_trace
#print axioms Frame.second_trace
end Bounds552.Cubic
