import ErdosGraph3.StarCubicExcess

/-!
# Eliminating components of order 50

The row and diagonal sums leave only orders ten and fifty
in the neighbourhood of a part of order fifty. Looking one
step further would make every order divisible by five.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

namespace Lift
open Matrix

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {i j k : V} {n : ℕ}


variable (h : Near G 19 3)
include h

theorem contacts50 (a : #(cell G i) = 50) (e : G.Adj i j) :
    #(cell G j) = 10 ∨ #(cell G j) = 50 := by
  let c (n : ℕ) (z : V) := if toCell G i z = n then (1:ℕ) else 0
  have b (z : V) :
      toCell G i z * toCell G z i + 6 * c 3 z + 4 * c 4 z = 5 * toCell G i z ∧
      2 * c 2 z + 3 * c 3 z + 4 * c 4 z ≤ toCell G i z := by
    by_cases u : toCell G i z = 0
    · simp [c,u]
    have v := witness h (Nat.pos_of_ne_zero u)
    rw [a] at v
    rcases v.fifty with ⟨_,p,q⟩|⟨_,p,q⟩|⟨_,p,q⟩|⟨_,p,q⟩ <;> norm_num [c,p,q]
  have f := sum_congr (show parts G = parts G from rfl) fun S _ => (b (pick i S)).1
  have g := sum_le_sum (s := parts G) fun S _ => (b (pick i S)).2
  simp only [sum_add_distrib,← mul_sum,diag h,tot h,a] at f g
  have w := single_le_sum (s := parts G) (f := fun S => c 2 (pick i S))
    (fun _ _ => Nat.zero_le _) (mem_image_of_mem (cell G) (mem_univ j))
  have t := possible h e
  rw [a] at t
  rcases t.fifty with ⟨v,_⟩|⟨_,p,_⟩|⟨v,_⟩|⟨v,_⟩
  · exact .inl v
  · have r : c 2 (pick i (cell G j)) = 1 := by simp [c,picked_left,p]
    omega
  · exact .inr v
  · exact .inr v

theorem next50 (a : #(cell G i) = 50) (j : V) : 5 ∣ #(cell G j) := by
  by_cases u : i ∈ cell G j
  · rw [same u,a]; decide
  have b : ¬ (gap G).Adj j i := fun e => u (in_cell.mpr e.reachable)
  rw [gap_iff] at b
  push Not at b
  obtain ⟨z,f,g⟩ := b (by rintro rfl; exact u (self _ _))
  rcases contacts50 h a g with d|d
  · have v := possible h f.symm
    have w := budget h z j
    rw [d] at v w
    exact v.ten w
  rcases contacts50 h d f.symm with q|q <;> rw [q] <;> decide

theorem no50 (i : V) : #(cell G i) ≠ 50 := by
  intro a
  have b : 5 ∣ ∑ S ∈ parts G, #S := by
    refine dvd_sum fun S u => ?_
    obtain ⟨j,_,rfl⟩ := mem_image.mp u
    exact next50 h a j
  rw [count,h.size] at b
  omega
end Lift

#print axioms Lift.contacts50
#print axioms Lift.next50
#print axioms Lift.no50
end Bounds552.Cubic
