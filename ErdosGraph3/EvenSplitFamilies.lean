import ErdosGraph3.EvenSplitIncrease
import ErdosGraph3.EvenParabolaResults
import ErdosGraph3.EvenTwistResults

/-!
# Three explicit families of recurrences

Use the parabola for C₆ and the twisted system for C₈ and
C₁₀. A simple star colouring provides an initial bound.
-/

noncomputable section
namespace Bounds555
open Finset SimpleGraph Function Bounds572
open scoped Classical

variable {V W A B C D : Type} {d k m n q r s t : ℕ}

variable [NeZero d]

theorem six_family : ScaleFamily 3 2 := by
  intro q h n k b w
  obtain ⟨F,_,_,s⟩ := field_of_size h
  have a : n ≤ Fintype.card (F × F × F) := by
    simp only [Fintype.card_prod,s]
    convert b using 1
    ring
  have c := increase (by decide) (Parabola.square (F := F)) a a w
  simpa [s,pow_two] using c

theorem large_family (u : 2 ≤ d) (y : d ≤ 5) : ScaleFamily d 4 := by
  intro q h n k b w
  obtain ⟨F,_,_,s⟩ := field_of_size h
  have a : n ≤ Fintype.card (Twist.Point F) := by
    simp only [Twist.Point,Fintype.card_prod,s]
    convert b using 1
    ring
  have c := increase u (Twist.square (F := F) u y) a a w
  rw [show Fintype.card (Twist.Index F) = q^4 by simp [Twist.Index,s];ring] at c
  exact c

theorem eight_family : ScaleFamily 4 4 := large_family (by decide) (by decide)
theorem ten_family : ScaleFamily 5 4 := large_family (by decide) (by decide)

lemma stars (u : 2 ≤ d) (n : ℕ) : Admits d n n := by
  refine ⟨min,fun _ _ => min_comm _ _,?_⟩
  intro p i c h
  have f (j : Fin (2*d)) : p j = c ∨ p (j+1) = c := by
    rcases le_total (p j) (p (j+1)) with l|l
    · exact .inl ((min_eq_left l).symm.trans (h j))
    exact .inr ((min_eq_right l).symm.trans (h j))
  have z := Fin.val_zero (n := 2*d)
  have a := inc_lt (i := (0 : Fin (2*d))) (by rw [Fin.val_zero];omega)
  have b := inc_lt (i := (0+1 : Fin (2*d))) (by omega)
  have g := inc_lt (i := (0+1+1 : Fin (2*d))) (by omega)
  rcases f 0 with e|e <;> rcases f (0+1+1) with z|z <;>
    have := i (e.trans z.symm) <;> omega

#print axioms six_family
#print axioms eight_family
#print axioms ten_family
#print axioms stars
end Bounds555
