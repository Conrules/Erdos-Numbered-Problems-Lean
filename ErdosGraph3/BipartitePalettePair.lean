import ErdosGraph3.BipartitePaletteCoset
import ErdosGraph3.BipartitePaletteDeterminant

/-!
# Two common neighbours with the same ratio coincide

Inside one nonzero colour a common neighbour determines a
root of a fixed equation. The determinant identity makes
this assignment injective, even in the presence of infinity.
-/

noncomputable section
namespace Bounds558.Palette
open Finset SimpleGraph Real
open scoped Classical

variable {V W I J : Type} {F : Type} [Field F] {q r t k s p m n N : ℕ}
  {x y : V} {C : V → V → I}

open Bounds766.Powers Polynomial
variable {u : Labels F r t}

abbrev Point (F : Type) (r : ℕ) := Fin r × Option F
variable {v w z b : Point F r} {i : Fin r}

def Main (u : Labels F r t) (i : Fin r) (v w : Point F r) :=
  pairing v.2 w.2 ^ t = u.val v.1 ^ t * (u.val w.1 ^ t * u.val i ^ t)

theorem Main.symm (h : Main u i v w) : Main u i w v := by
  rw [Main,flip,h]
  ring

theorem Main.nz (h : Main u i v w) (a : 0 < t) : pairing v.2 w.2 ≠ 0 := by
  intro e
  unfold Main at h
  rw [e,zero_pow a.ne'] at h
  exact mul_ne_zero (pow_ne_zero _ (u.nz _))
    (mul_ne_zero (pow_ne_zero _ (u.nz _)) (pow_ne_zero _ (u.nz _))) h.symm

theorem Main.column (h : Main u i v z) (g : Main u i w z) (e : v.2 = w.2) : v = w := by
  refine Prod.ext (u.uniq (mul_right_cancel₀
    (mul_ne_zero (pow_ne_zero t (u.nz z.1)) (pow_ne_zero t (u.nz i))) ?_)) e
  rw [← h,← g,e]

def ratio (v w z : Point F r) := pairing v.2 z.2 / pairing w.2 z.2

theorem Main.root (h : Main u i v z) (g : Main u i w z) :
    ratio v w z ^ t = (u.val v.1 / u.val w.1)^t := by
  rw [ratio,div_pow,h,g,div_pow,mul_div_mul_right _ _
    (mul_ne_zero (pow_ne_zero _ (u.nz _)) (pow_ne_zero _ (u.nz _)))]

theorem Main.unique (a : 0 < t) (ne : v ≠ w)
    (h : Main u i v z) (g : Main u i w z) (h' : Main u i v b) (g' : Main u i w b)
    (r : ratio v w z = ratio v w b) : z = b := by
  have p := (div_eq_div_iff (g.nz a) (g'.nz a)).mp r
  exact h.symm.column h'.symm ((determinant p).resolve_left (fun e => ne (h.column g e)))

#print axioms Main.symm
#print axioms Main.nz
#print axioms Main.column
#print axioms Main.root
#print axioms Main.unique
end Bounds558.Palette
