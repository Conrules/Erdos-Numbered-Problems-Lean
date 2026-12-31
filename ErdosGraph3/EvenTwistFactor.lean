import ErdosGraph3.EvenTwistSums
import ErdosGraph3.EvenTwistMoment

/-!
# Factoring the remaining area using minors

After multiplying by the common scaled increment, the
area is a product of determinants. No division by that
common value is required. The factorization uses one
Plücker relation and one coordinate identity.
-/

noncomputable section
namespace Bounds572.Twist
open Function
open scoped Classical

variable {F : Type} [Field F] {a b c d e i j k : Option F} {r s t u v : F}

variable {x y z w p : Point F}

lemma minor (a b c d e : Option F) :
    lo c * det b c * det d a * det d e - lo d * det b d * det c a * det c e +
      lo d * det c d * det c a * det b e =
    -(lo a * det b c * det c d * det d e) := by
  linear_combination det b c * det d e * coordinate a c d +
    lo d * det c a * plucker b c d e

lemma factor (a b c d e : Option F) :
    coeff a d b c e * term a b c + coeff a c b d e * term a b d +
      coeff a b c d e * term a c d =
    -(lo a * det b a * (det b c)^2 * det b d * (det c d)^2 * det d e) := by
  unfold coeff term
  rw [swap d b,swap d c,swap c b]
  linear_combination det b a * det b c * det b d * det c d * minor a b c d e

lemma vanish (l : s*coeff a b c d e = t*coeff a c b d e)
    (m : s*coeff a b c d e = u*coeff a d b c e)
    (h : s*t*term a b c + s*u*term a b d + t*u*term a c d = 0) :
    s*t*u * (lo a * det b a * (det b c)^2 * det b d * (det c d)^2 * det d e) = 0 := by
  have first := factor a b c d e
  linear_combination s*t*u * first + s*t*term a b c * m + s*u*term a b d * l -
    s*coeff a b c d e * h

#print axioms minor
#print axioms factor
#print axioms vanish
end Bounds572.Twist
