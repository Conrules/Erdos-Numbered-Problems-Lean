import ErdosGraph3.CubeSecantBounds

/-!
# Weighted signed adjacency of the cube

We use L. Wang's refinement method from sections 2 and 3 of
https://arxiv.org/abs/2611.14906. Our goal is to expose a
prescribed weight in a constant-field signing, giving
additional families of exact two-color values.

A finite list of weights acts on the corresponding initial
segment of a binary sequence. Any remaining coordinates are
parameters, which may be fixed when passing to a finite cube.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Weights

variable {w v z : List ℕ} {a b c d r n k t : ℕ} {P : ℤ → Prop}

abbrev Word := ℕ → Bool

def push (b : Bool) (x : Word) : Word
  | 0 => b
  | j+1 => x j

def rest (x : Word) : Word := fun j => x (j+1)

@[simp] theorem first_push (b : Bool) (x : Word) : push b x 0 = b := rfl
@[simp] theorem rest_push (b : Bool) (x : Word) : rest (push b x) = x := rfl
@[simp] theorem push_rest (x : Word) : push (x 0) (rest x) = x := by
  funext j
  cases j <;> rfl

theorem decompose (x : Word) : ∃ b y, x = push b y := ⟨_,_,(push_rest x).symm⟩

def unit (b : Bool) : ℤ := if b then -1 else 1
abbrev IsSign (y : ℤ) := y = 1 ∨ y = -1

theorem unit_sign (b : Bool) : IsSign (unit b) := by cases b <;> decide

theorem IsSign.mul {x y : ℤ} (h : IsSign x) (k : IsSign y) : IsSign (x*y) := by
  rcases h with rfl|rfl <;> rcases k with rfl|rfl <;> decide

theorem IsSign.self {x : ℤ} (h : IsSign x) : x*x = 1 := by rcases h with rfl|rfl <;> decide

def op : List ℕ → (Word → ℤ) → Word → ℤ
  | [], _, _ => 0
  | a::ws, f, x => a*f (push (!x 0) (rest x)) + unit (x 0)*op ws (fun y => f (push (x 0) y)) (rest x)

@[simp] theorem op_nil (f : Word → ℤ) (x : Word) : op [] f x = 0 := rfl

theorem op_push (a : ℕ) (w : List ℕ) (f : Word → ℤ) (b : Bool) (x : Word) :
    op (a::w) f (push b x) = a*f (push (!b) x) + unit b * op w (fun y => f (push b y)) x := rfl

theorem op_scale (w : List ℕ) (c : ℤ) (f : Word → ℤ) (x : Word) :
    op w (fun y => c*f y) x = c*op w f x := by
  induction w generalizing f x with
  | nil => simp
  | cons a w ih =>
    obtain ⟨b,x,rfl⟩ := decompose x
    rw [op_push,op_push,ih]
    ring

theorem op_mul (w : List ℕ) (k : ℕ) (f : Word → ℤ) (x : Word) :
    op (w.map (k*·)) f x = k*op w f x := by
  induction w generalizing f x with
  | nil => simp
  | cons a w ih =>
    obtain ⟨b,x,rfl⟩ := decompose x
    rw [List.map_cons,op_push,op_push,ih,Nat.cast_mul]
    ring

def Field (w : List ℕ) (P : ℤ → Prop) :=
  ∃ f : Word → ℤ, (∀ x, IsSign (f x)) ∧ ∀ x, P (f x * op w f x)

theorem single (a : ℕ) : Field [a] (fun v => v = a) := by
  refine ⟨fun _ => 1,fun _ => Or.inl rfl,fun x => ?_⟩
  obtain ⟨b,x,rfl⟩ := decompose x
  simp [op_push]

theorem Field.mul (h : Field w (fun v => v = r)) (k : ℕ) :
    Field (w.map (k*·)) (fun v => v = ↑(k*r)) := by
  obtain ⟨f,u,g⟩ := h
  exact ⟨f,u,fun x => by rw [op_mul,mul_left_comm,g,Nat.cast_mul]⟩

end Weights

#print axioms Weights.op_scale
#print axioms Weights.op_mul
#print axioms Weights.single
#print axioms Weights.Field.mul
end Bounds86
