import ErdosGraph3.EvenTwistLines

/-!
# Motion along the four base coordinates

A linear functional on the base has a cubic increment.
Three chosen direction factors make it vanish on all steps
in any of the three indicated directions.
-/

noncomputable section
namespace Bounds572.Twist
open Function
open scoped Classical

variable {F : Type} [Field F] {a b c d e i j k : Option F} {r s t u v : F}

variable {x y z w p : Point F}

lemma finite (h : Step label x y (some r)) : ∃ t : F, Move x y (some r) t := by
  have k := h.stay
  simp only [label,Prod.mk.injEq] at k
  obtain ⟨b,c,d,e⟩ := k
  have w : slope x (some r) = slope y (some r) := by
    simp only [slope,lo,hi]
    linear_combination -r^2*b + 2*r*c - d
  rw [w] at e
  have f : X x ≠ X y := by
    intro a
    rw [a] at b c d e
    exact h.ne (point_ext a (sub_left_inj.mp b) (sub_left_inj.mp c) (sub_left_inj.mp d)
      (sub_left_inj.mp e))
  refine ⟨X y-X x,sub_ne_zero.mpr f.symm,?_,?_,?_,?_,?_⟩
  · simp [lo]
  · simp only [lo,hi]
    linear_combination -b
  · simp only [lo,hi]
    linear_combination -c
  · simp only [hi]
    linear_combination -d
  rw [w]
  linear_combination -e

lemma move (h : Step label x y a) : ∃ t : F, Move x y a t := by
  cases a
  · exact at_infinity h
  exact finite h

def bracket (a b c : Option F) (x : Point F) :=
  X x * (hi a*hi b*hi c)
    - Y x * (lo a*hi b*hi c + hi a*lo b*hi c + hi a*hi b*lo c)
    + Z x * (lo a*lo b*hi c + lo a*hi b*lo c + hi a*lo b*lo c)
    - U x * (lo a*lo b*lo c)

lemma Move.diff (h : Move x y a t) (i j k : Option F) :
    bracket i j k y - bracket i j k x = t * det a i * det a j * det a k := by
  unfold bracket det
  rw [h.first,h.second,h.third,h.fourth]
  ring

#print axioms finite
#print axioms move
#print axioms Move.diff
end Bounds572.Twist
