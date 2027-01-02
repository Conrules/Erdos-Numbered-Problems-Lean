import ErdosGraph3.SplitDeleteSeparate
import ErdosGraph3.SplitDeleteUnit

/-!
# Pair tests from the usual rectangular estimates

The pair condition used by upper deletion follows from tests on
indicator rectangles in the two coordinate laws alone. This step
also handles zero probability atoms.
-/

noncomputable section
namespace Bounds562.Star.Delete
open Finset SimpleGraph Real
open scoped Classical

open Split

variable {I X : Type} [DecidableEq I]
  {e a b E : Finset I} {k n : ℕ} {f g h K F : (I → X) → ℝ}
  {A B C p q r H L D δ η ε : ℝ}

variable [Fintype I] [Fintype X] {S : I → Law X}

variable {i j : I} {u v : X → ℝ}

theorem pair_mean (S : I → Law X) (d : i ≠ j) (F : X → X → ℝ) :
    integral S (fun x => F (x i) (x j)) = mean (S i) (fun a => mean (S j) (F a)) := by
  rw [integral,Graph.single S j]
  simp only [Function.update_self,Function.update_of_ne d]
  exact Graph.marginal S i (fun a => mean (S j) (F a))

theorem from_rectangle {F : X → X → ℝ} (d : i ≠ j)
    (h : Rectangle (S j) (S i) F p ε) :
    Pair S {i,j} (fun x => F (x i) (x j)) p ε := by
  intro f A t
  obtain ⟨a,b,u,v,k⟩ := t.separate
  have q := h.test a b 1 zero_le_one u v
  have l : integral S f = A * (mean (S i) a * mean (S j) b) := by
    rw [show f = fun x => A * (a (x i)*b (x j)) from funext k,
      pair_mean S d (fun x y => A*(a x*b y))]
    simp only [left,right]
  have r : integral S (fun x => f x * F (x i) (x j)) = A * val (S j) (S i) F a b := by
    have e (x : I → X) : f x * F (x i) (x j) = A*(a (x i)*(F (x i) (x j)*b (x j))) := by
      rw [k]
      ring
    simp only [e]
    rw [pair_mean S d (fun x y => A*(a x*(F x y*b y))),val]
    simp only [left]
  rw [l,r]
  linarith only [mul_le_mul_of_nonneg_left q t.bound.1]

#print axioms pair_mean
#print axioms from_rectangle
end Bounds562.Star.Delete
