import ErdosGraph3.EvenPolarityFold

/-!
# An unordered pair determines a linear function

For two different first coordinates, prescribe one value
at each endpoint. The coefficients of the line through the
two points form a symmetric colour.
-/

noncomputable section
namespace Bounds555
open Finset SimpleGraph Function Bounds572
open scoped Classical

namespace LinearTag

variable {F : Type} [Field F] {x y : F}

def eval (c : F × F) (x : F) := c.1*x + c.2

def join (x u y v : F) : F × F :=
  let m := (u-v)/(x-y)
  (m,u-m*x)

lemma hit (x u y v : F) : eval (join x u y v) x = u := by
  simp [eval,join]

lemma reverse (h : x ≠ y) (u v : F) : join x u y v = join y v x u := by
  have t := sub_ne_zero.mpr h
  have e : (v-u)/(y-x) = (u-v)/(x-y) := by
    rw [← neg_sub u v,← neg_sub x y,neg_div_neg_eq]
  unfold join
  dsimp
  rw [e]
  congr 1
  field_simp
  ring

lemma hit_right (h : x ≠ y) (u v : F) : eval (join x u y v) y = v := by
  rw [reverse h,hit]

end LinearTag
#print axioms LinearTag.hit
#print axioms LinearTag.reverse
#print axioms LinearTag.hit_right
end Bounds555
