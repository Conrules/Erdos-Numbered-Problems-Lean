import ErdosGraph3.CubeFibresCircle

/-!
# A base relation on four field coordinates

A symmetric bilinear constraint and a squared distance
constraint are imposed. Two common neighbours would give
two homogeneous linear equations on their difference.
The determinant is nonzero for any two distinct row
coordinates because 2 is not a square.
-/

noncomputable section
namespace Bounds576
open Finset SimpleGraph Bounds567.Cube
open scoped Classical

variable {F : Type*} [Field F]

abbrev Space (F : Type*) := (F × F) × (F × F)

def form (a b : F × F) := (a.1+a.2)*b.1 + (a.1-a.2)*b.2

def incident (a b : Space F) : Prop :=
  a.2.1+b.2.1 = form a.1 b.1 ∧ a.2.2+b.2.2 = norm (a.1-b.1)

lemma mirror ⦃a b : Space F⦄ (h : incident a b) : incident b a := by
  rcases h with ⟨i,j⟩
  constructor
  · rw [add_comm,i]
    unfold form
    ring
  rw [add_comm,j]
  simp only [norm,Prod.fst_sub,Prod.snd_sub]
  ring

lemma detect {u v w z : F} (ns : ¬ IsSquare (2:F))
    (a : (u+v)*w+(u-v)*z = 0) (b : u*w+v*z = 0) :
    (u = 0 ∧ v = 0) ∨ (w = 0 ∧ z = 0) := by
  by_cases e : (u+v)^2 = 2*u^2
  · have p := nonsq ns e
    rw [p] at e
    simp only [zero_add,zero_pow (by decide : 2 ≠ 0),mul_zero,sq_eq_zero_iff] at e
    exact .inl ⟨p,e⟩
  right
  have r := sub_ne_zero.mpr e
  constructor
  · apply mul_left_cancel₀ r
    linear_combination v*a - (u-v)*b
  apply mul_left_cancel₀ r
  linear_combination -u*a + (u+v)*b

variable {a b x y : Space F}

lemma fix_first (p : incident a x) (q : incident b x) (e : a.1 = b.1) : a = b := by
  rcases p with ⟨p,r⟩
  rw [e] at p r
  exact Prod.ext e (Prod.ext (add_right_cancel (p.trans q.1.symm))
    (add_right_cancel (r.trans q.2.symm)))

theorem thin (ns : ¬ IsSquare (2:F)) (two : (2:F) ≠ 0) :
    Thin (incident (F := F)) := by
  intro a b x y p q r s
  let u := a.1.1-b.1.1
  let v := a.1.2-b.1.2
  let w := x.1.1-y.1.1
  let z := x.1.2-y.1.2
  have l : (u+v)*w+(u-v)*z = 0 := by
    dsimp [u,v,w,z]
    unfold incident form at p q r s
    linear_combination -p.1 + q.1 + r.1 - s.1
  have m : u*w+v*z = 0 := by
    apply mul_left_cancel₀ two
    dsimp [u,v,w,z]
    simp only [incident,norm,Prod.fst_sub,Prod.snd_sub] at p q r s
    linear_combination p.2 - q.2 - r.2 + s.2
  rcases detect ns l m with ⟨i,j⟩|⟨i,j⟩
  · exact .inl (fix_first p q (Prod.ext (sub_eq_zero.mp i) (sub_eq_zero.mp j)))
  exact .inr (fix_first (mirror p) (mirror r) (Prod.ext (sub_eq_zero.mp i) (sub_eq_zero.mp j)))

#print axioms mirror
#print axioms detect
#print axioms thin
end Bounds576
