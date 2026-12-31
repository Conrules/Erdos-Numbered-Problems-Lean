import ErdosGraph3.EvenTwistMotion

/-!
# A quadratic potential for each base direction

Subtract the linear contribution at the initial point and
add a multiple of XZ−Y². Its increment is determined by a
triangular sum of direction pairs. The formula is integral
and needs no division by small integers.
-/

noncomputable section
namespace Bounds572.Twist
open Function
open scoped Classical

variable {F : Type} [Field F] {a b c d e i j k : Option F} {r s t u v : F}

variable {x y z w p : Point F}

def rate (a : Option F) (x : Point F) (d : Option F) :=
  lo a * slope x d + hi a * (X x * lo d * hi d^2 - 2*Y x*lo d^2*hi d + Z x*lo d^3)

def total (a : Option F) (p x : Point F) :=
  lo a * (H x - (-Y p * Z x + 2*Z p*Y x - U p*X x)) +
  hi a * (X x*Z x-Y x^2 - (X p * Z x - 2*Y p*Y x + Z p*X x))

def term (a b c : Option F) := det b a * lo c * (det b c)^2

@[simp] lemma term_self (a b : Option F) : term a b b = 0 := by simp [term]
@[simp] lemma term_first (a b : Option F) : term a a b = 0 := by simp [term]

lemma Move.shift (h : Move x y b t) (a d : Option F) :
    rate a y d = rate a x d + t*term a b d := by
  unfold rate slope term det
  rw [h.first,h.second,h.third,h.fourth]
  ring

lemma Move.slope (h : Move x y b t) (a : Option F) : rate a y b = rate a x b := by
  simp [h.shift]

lemma Move.gain (h : Move x y b t) (a : Option F) (p : Point F) :
    total a p y - total a p x = t*(rate a x b - rate a p b) := by
  unfold total
  rw [h.first,h.second,h.third,h.last]
  unfold rate Twist.slope
  ring

#print axioms Move.shift
#print axioms Move.slope
#print axioms Move.gain
end Bounds572.Twist
