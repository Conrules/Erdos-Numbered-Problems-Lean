import ErdosGraph3.CubeSigningExact

/-!
# Products of functions on consecutive blocks

The prefix product conjugates the signed adjacency to
its negative. On consecutive blocks the second term of
the product rule picks up precisely this prefix product.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Fold

open Bounds86.Weights Bounds86.Signing

variable {w v : List ℕ} {m n p q : ℕ}

def first : ℕ → Word → Word
  | 0,_ => fun _ => false
  | n+1,x => push (x 0) (first n (rest x))

def after : ℕ → Word → Word
  | 0,x => x
  | n+1,x => after n (rest x)

def tensor (n : ℕ) (f g : Word → ℤ) (x : Word) :=
  f (first n x) * g (after n x)

theorem op_add (w : List ℕ) (f g : Word → ℤ) (x : Word) :
    op w (fun y => f y+g y) x = op w f x + op w g x := by
  induction w generalizing f g x with
  | nil => simp
  | cons a w ih =>
    obtain ⟨b,x,rfl⟩ := decompose x
    rw [op_push,op_push,op_push,ih]
    ring

theorem first_phase (n : ℕ) (x : Word) : phase n (first n x) = phase n x := by
  induction n generalizing x with
  | zero => simp [phase]
  | succ n ih =>
    obtain ⟨b,x,rfl⟩ := decompose x
    rw [first,first_push,rest_push,phase_next,phase_next,ih]

theorem negate (w : List ℕ) (f : Word → ℤ) (x : Word) :
    op w (fun y => phase w.length y*f y) x = -phase w.length x * op w f x := by
  induction w generalizing f x with
  | nil => simp
  | cons a w ih =>
    obtain ⟨b,x,rfl⟩ := decompose x
    have e : unit (!b) = -unit b := by cases b <;> decide
    simp only [List.length_cons,op_push,phase_next,e,mul_assoc]
    rw [op_scale,ih]
    ring

theorem product (w v : List ℕ) (f g : Word → ℤ) (x : Word) :
    op (w++v) (tensor w.length f g) x =
      op w f (first w.length x)*g (after w.length x) +
      phase w.length x*f (first w.length x)*op v g (after w.length x) := by
  induction w generalizing f x with
  | nil =>
    simp only [List.nil_append,List.length_nil,op_nil,zero_mul,zero_add,phase,range_zero,
      prod_empty,one_mul]
    exact op_scale v (f (first 0 x)) g x
  | cons a w ih =>
    obtain ⟨b,x,rfl⟩ := decompose x
    rw [List.cons_append,op_push,List.length_cons,first,first_push,rest_push,
      after,rest_push,phase_next,op_push]
    have h (j : Bool) (y : Word) : tensor (w.length+1) f g (push j y) =
        tensor w.length (fun z => f (push j z)) g y := rfl
    simp only [h]
    rw [ih]
    unfold tensor
    ring

end Fold

#print axioms Fold.op_add
#print axioms Fold.first_phase
#print axioms Fold.negate
#print axioms Fold.product
end Bounds86
