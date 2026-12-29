import ErdosGraph3.SevenBrownPerp

/-!
# A nonsquare level of xy+z² in three coordinates

An isotropic difference of two level points would force the
level to be a square. Consequently a line through two distinct
points of the level has no third point there.
-/

noncomputable section
namespace Bounds766.Brown
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

variable {F : Type*} [Field F] {d t : F} {a b c x y z u v w : F × F × F}

def Q (x : F × F × F) := x.1*x.2.1 + x.2.2*x.2.2

def dual (x : F × F × F) : F × F × F := (x.2.1,x.1,2*x.2.2)

def BadSquare (d : F) := ∀ z : F, d ≠ z*z

lemma nonzero (hd : BadSquare d) : d ≠ 0 := by simpa using hd 0

lemma quadratic (x y : F × F × F) (t : F) :
    Q (x + t • y) = Q x + t*inner3 (dual x) y + t^2*Q y := by
  simp [Q,inner3,dual]
  ring

lemma equation (h : Q (x+y) = Q x) : inner3 (dual x) y + Q y = 0 := by
  have p := quadratic x y 1
  rw [one_smul,h] at p
  linear_combination -p

lemma isotropic (hd : BadSquare d) (p : Q x = d) (h : Q y = 0)
    (e : inner3 (dual x) y = 0) : y = 0 := by
  have a : y.1 = 0 := by
    by_contra n
    apply hd ((y.1*x.2.2-x.1*y.2.2)/y.1)
    unfold Q at p h
    simp only [inner3,dual] at e
    field_simp
    linear_combination -y.1^2 * p - x.1^2 * h + x.1*y.1 * e
  have b : y.2.1 = 0 := by
    by_contra n
    apply hd ((y.2.1*x.2.2-x.2.1*y.2.2)/y.2.1)
    unfold Q at p h
    simp only [inner3,dual] at e
    field_simp
    linear_combination -y.2.1^2 * p - x.2.1^2 * h + x.2.1*y.2.1 * e
  have c : y.2.2 = 0 := by simpa [Q,a] using h
  exact Prod.ext a (Prod.ext b c)

lemma secant (hd : BadSquare d) (p : Q x = d) (q : Q y = d) (xy : x ≠ y) :
    Q (y-x) ≠ 0 := by
  intro t
  have e := equation (x := x) (y := y-x) (by rw [add_sub_cancel,q,p])
  rw [t,add_zero] at e
  exact xy (sub_eq_zero.mp (isotropic hd p t e)).symm

lemma independent (hd : BadSquare d) (p : Q x = d) (q : Q y = d) (r : Q z = d)
    (s : Apart x y z) : Independent (y-x) (z-x) := by
  refine ⟨sub_ne_zero.mpr s.1.symm,?_⟩
  intro t h
  have l := secant hd p q s.1
  have e := equation (x := x) (y := y-x) (by rw [add_sub_cancel,q,p])
  have f := quadratic x (y-x) t
  rw [← h,add_sub_cancel,r,p] at f
  have a : t*(t-1)*Q (y-x) = 0 := by linear_combination -f - t*e
  rcases mul_eq_zero.mp ((mul_eq_zero.mp a).resolve_right l) with u|u
  · rw [u,zero_smul] at h
    exact s.2.1 (sub_eq_zero.mp h).symm
  rw [sub_eq_zero.mp u,one_smul] at h
  exact s.2.2 (sub_left_inj.mp h).symm

#print axioms isotropic
#print axioms secant
#print axioms independent
end Bounds766.Brown
