import ErdosGraph3.CubeFoldHamming

/-!
# Appending a perfectly covered block

Use the code and its complement as the two states of the
new bit. The extra prefix sign on the code cancels a parity
factor in the product rule. This permits iteration.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Fold

open Bounds86.Weights Bounds86.Signing

variable {w v : List ℕ} {m n p q : ℕ}

def stitch (w : List ℕ) (p : ℕ) (C : Word → Bool) (f g : Word → ℤ) (x : Word) :=
  tensor w.length f (usual p C) x +
  tensor w.length (fun y => phase w.length y*g y) (rare C) x

theorem stitch_op (w : List ℕ) (p : ℕ) (C : Word → Bool)
    (f g : Word → ℤ) (x : Word) :
    op (w ++ List.replicate p 1) (stitch w p C f g) x =
      stitch w p C (fun y => op w f y + g y) (fun y => p*f y - op w g y) x := by
  unfold stitch
  rw [op_add,product,product,negate,usual_step]
  simp only [tensor,first_phase,← show usual p C = op (List.replicate p 1) (rare C) from rfl]
  have k := (signs w.length x).self
  linear_combination g (first w.length x) * usual p C (after w.length x) * k

def tag (m p : ℕ) (C : Word → Bool) (x : Word) :=
  mark p C (after m x) * (if C (after m x) then phase m x else 1)

variable {C : Word → Bool}

theorem tag_sign (t : Perfect p C) (m : ℕ) (x : Word) : IsSign (tag m p C x) := by
  apply (t.mark_sign _).mul
  split
  · exact signs _ _
  exact Or.inl rfl

theorem stitch_eval (t : Perfect p C) (w : List ℕ)
    (f g : Word → ℤ) (x : Word) :
    stitch w p C f g x = tag w.length p C x *
      (if C (after w.length x) then g (first w.length x) else f (first w.length x)) := by
  cases h : C (after w.length x) with
  | false =>
    simp [stitch,tensor,tag,mark,h,rare,mul_comm]
  | true =>
    simp [stitch,tensor,tag,mark,h,rare,t.zero h,first_phase]

end Fold

#print axioms Fold.stitch_op
#print axioms Fold.tag_sign
#print axioms Fold.stitch_eval
end Bounds86
