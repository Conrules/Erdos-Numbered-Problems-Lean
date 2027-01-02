import ErdosGraph3.BipartitePaletteBase

/-!
# A bilinear form on the projective line

A vanishing two-by-two minor forces the row points or
the column points to agree. Each point also has a unique
orthogonal partner.
-/

noncomputable section
namespace Bounds558.Palette
open Finset SimpleGraph Real
open scoped Classical

variable {V W I J : Type} {F : Type} [Field F] {q r t k s p m n N : ℕ}
  {x y : V} {C : V → V → I}

open Bounds766.Powers Polynomial
variable {u : Labels F r t}

/-- Finite points have coordinates (1,a), infinity has coordinates (0,1). -/
def first : Option F → F
  | none => 0
  | some _ => 1

def second : Option F → F
  | none => 1
  | some x => x

def pairing (a b : Option F) := first a * second b + second a * first b
def bracket (a b : Option F) := first a * second b - second a * first b

lemma flip (x y : Option F) : pairing y x = pairing x y := by
  unfold pairing
  ring

theorem parallel (x y : Option F) : bracket x y = 0 ↔ x = y := by
  cases x <;> cases y <;> simp [bracket,first,second,sub_eq_zero,eq_comm]

theorem determinant {x y z w : Option F}
    (h : pairing x z * pairing y w = pairing x w * pairing y z) :
    x = y ∨ z = w := by
  rw [← parallel,← parallel,mul_eq_zero.symm]
  unfold pairing at h
  unfold bracket
  linear_combination -h

lemma orthogonal {x y z : Option F} (h : pairing x z = 0)
    (w : pairing y z = 0) : x = y := by
  cases x <;> cases y <;> cases z <;>
    simp [pairing,first,second] at h w ⊢
  exact add_left_cancel (h.trans w.symm)

#print axioms flip
#print axioms parallel
#print axioms determinant
#print axioms orthogonal
end Bounds558.Palette
