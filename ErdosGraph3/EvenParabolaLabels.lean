import ErdosGraph3.EvenCircuitDual

/-!
# A parabola and its point at infinity

Use lines in three-space with directions (1,d,d²) and (0,0,1).
The affine part is the Wenger construction in its geometric form.
The point at infinity adds another parallel class.
-/

noncomputable section
namespace Bounds572.Parabola
open Finset SimpleGraph Function
open scoped Classical

variable {F : Type} [Field F] {x y : F × F × F} {d a b : F} {m n t q : ℕ}

def first (x : F × F × F) (d : F) := x.2.1 - d*x.1
def second (x : F × F × F) (d : F) := x.2.2 - d^2*x.1

def label (x : F × F × F) : Option F → F × F
  | none => (x.1, x.2.1)
  | some d => (first x d,second x d)

def weight (a b : F) (x : F × F × F) := x.2.2 - (a+b)*x.2.1 + a*b*x.1

lemma affine (s : Step label x y (some d)) :
    x.1 ≠ y.1 ∧ x.2.1-y.2.1 = d*(x.1-y.1) ∧ x.2.2-y.2.2 = d^2*(x.1-y.1) := by
  have u : first x d = first y d := congrArg Prod.fst s.stay
  have w : second x d = second y d := congrArg Prod.snd s.stay
  unfold first at u
  unfold second at w
  refine ⟨fun h => s.ne (Prod.ext h (Prod.ext ?_ ?_)),?_,?_⟩
  · rw [h] at u
    exact sub_left_inj.mp u
  · rw [h] at w
    exact sub_left_inj.mp w
  · linear_combination u
  linear_combination w

lemma vertical (s : Step label x y none) :
    x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2 ≠ y.2.2 := by
  have a : x.1 = y.1 := (Prod.mk.inj s.stay).1
  have b : x.2.1 = y.2.1 := (Prod.mk.inj s.stay).2
  exact ⟨a,b,fun e => s.ne (Prod.ext a (Prod.ext b e))⟩

lemma quadratic (s : Step label x y (some d)) (a b : F) :
    weight a b x - weight a b y = (x.1-y.1)*(d-a)*(d-b) := by
  unfold weight
  linear_combination (affine s).2.2 - (a+b)*(affine s).2.1

#print axioms affine
#print axioms vertical
#print axioms quadratic
end Bounds572.Parabola
