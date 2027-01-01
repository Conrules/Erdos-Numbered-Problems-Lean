import ErdosGraph3.LocalMooreScores

/-!
# Excluding order 13 and forcing equality at 14

At order 13 there would be exactly five vertices of degree
four, contradicting the restricted inequality. At order 14
there must be six and every pointwise estimate is tight.
-/

noncomputable section
namespace Bounds667.Moore
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg backward deg_add)
open Bounds552 (Thin)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S A B T L P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

lemma impossible13 (f : Frame G S 13) : False := by
  have b := f.high_bounds
  have r := f.restriction
  have s : #(high G S) = 5 := by omega
  rw [s] at r
  exact (by decide : ¬(5*(5*4)+5*bonus 13 ≤ 5*3+5*5+13*6)) r

theorem thirteen (h : Limit G 4 3) : Limit G 13 21 := by
  intro S i
  by_contra! a
  exact impossible13 (build h le_rfl (by decide) i
    (twelve h (by decide) (by decide)) a)

theorem six (f : Frame G S 14) : #(high G S) = 6 := by
  have b := f.high_bounds
  have r := f.restriction
  obtain s|s|s : #(high G S) = 6 ∨ #(high G S) = 7 ∨ #(high G S) = 8 := by omega
  · exact s
  · rw [s,bonus] at r;omega
  rw [s,bonus] at r
  omega

theorem equality (f : Frame G S 14) (i : x ∈ S) :
    left G S 14 x = right G S x := by
  refine le_antisymm (f.point x) (le_of_not_gt ?_)
  intro v
  have t := sum_lt_sum (fun y (_ : y ∈ S) => f.point y) ⟨x,i,v⟩
  have r := t.trans_le f.right_sum
  rw [left_sum,six f,bonus] at r
  omega
#print axioms impossible13
#print axioms thirteen
#print axioms six
#print axioms equality
end Bounds667.Moore
