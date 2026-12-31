import ErdosGraph3.EvenTwistArea

/-!
# The area of a four-step or five-step circuit

The first step changes none of the relevant rates. The
last step contributes zero because it returns to the base
point. Only pairs among the middle steps remain.
-/

noncomputable section
namespace Bounds572.Twist
open Function
open scoped Classical

variable {F : Type} [Field F] {a b c d e i j k : Option F} {r s t u v : F}

variable {x y z w p : Point F}

lemma Move.initial (h : Move x y a r) (b : Option F) : rate a y b = rate a x b := by
  simp [h.shift]

lemma Move.opening (h : Move x y a r) : total a x y - total a x x = 0 := by
  rw [h.gain,sub_self,mul_zero]

lemma Move.closing (h : Move y x e v) (a : Option F) : total a x x - total a x y = 0 := by
  rw [h.gain,h.slope a,sub_self,mul_zero]

lemma four_terms (A : Move x y a r) (B : Move y z b s) (C : Move z w c t) (D : Move w x d u) :
    s*t*term a b c = 0 := by
  have l := B.gain a x
  have m := C.gain a x
  rw [A.initial] at l
  rw [B.shift,A.initial] at m
  linear_combination -A.opening - l - m - D.closing a

lemma five_terms (A : Move x y a r) (B : Move y z b s) (C : Move z w c t)
    (D : Move w p d u) (E : Move p x e v) :
    s*t*term a b c + s*u*term a b d + t*u*term a c d = 0 := by
  have l := B.gain a x
  have m := C.gain a x
  have n := D.gain a x
  rw [A.initial] at l
  rw [B.shift,A.initial] at m
  rw [C.shift,B.shift,A.initial] at n
  linear_combination -A.opening - l - m - n - E.closing a

#print axioms four_terms
#print axioms five_terms
end Bounds572.Twist
