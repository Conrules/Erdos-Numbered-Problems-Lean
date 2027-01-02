import ErdosGraph3.SplitAttachWeight
import ErdosGraph3.SplitAttachLower

/-!
# Weighted attachment without thresholding each marked event

We charge the sharp errors just once at the cap of the whole input
weight. There is no division by a tolerance in the integral estimate.
In particular the product of all initial pair weights may remain in
the experiment.
-/

noncomputable section
namespace Bounds562.Star.Attach
open Finset SimpleGraph Real
open scoped Classical

open Split Copies

variable {X V J Y : Type} [Fintype X] [Fintype V] [Fintype J] [Fintype Y]
  {μ : Law V} {σ : Law X} {a b c d e M H R L η ε δ : ℝ} {n k : ℕ}
  {F : X → V → ℝ} {P : X → Prop} {B : J → X → V → Prop}

variable {Q : X → Prop}

variable {W f : X → ℝ} {A : ℝ}

def joint (σ : Law X) (μ : Law V) (W : X → ℝ) (P : X → Prop) (F : X → V → ℝ)
    (B : J → X → V → Prop) := avg σ (fun x => W x * gain μ F B x) P

omit [Fintype J] in
theorem joint_eq (σ : Law X) (μ : Law V) (W : X → ℝ) (P : X → Prop) (F : X → V → ℝ)
    (B : J → X → V → Prop) :
    joint σ μ W P F B =
      avg (σ.prod μ) (fun t => W t.1 * F t.1 t.2) (fun t => P t.1 ∧ safe B t.1 t.2) := by
  unfold joint gain avg
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl ?_
  intro x _
  by_cases h : P x
  · simp only [if_pos h,mul_sum]
    apply sum_congr rfl
    intro v _
    by_cases k : safe B x v <;> simp [h,k,Law.prod]
    ring
  simp [h]

theorem integral (u : ∀ x v, 0 ≤ F x v) (d : 0 ≤ δ)
    (h : pr σ (fun x => P x ∧ z μ F x < 1-δ) ≤ ε)
    (t : Against σ P (total μ F B) c e) (p : 0 ≤ A)
    (cap : ∀ x, 0 ≤ W x ∧ W x ≤ A) :
    (1-δ-c) * avg σ W P - A*(ε+e) ≤ joint σ μ W P F B := by
  have m := lower_weight h (by linarith) (fun x => mean_nonneg μ (u x)) p cap
  have y := t.weight p cap
  have zle : avg σ (fun x => W x * z μ F x) P ≤
      joint σ μ W P F B + avg σ (fun x => W x * total μ F B x) P := by
    rw [joint,avg,avg,avg,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    by_cases g : P x
    · rw [if_pos g,if_pos g,if_pos g,← mul_add,← mul_add]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (remaining u B μ x) (cap x).1) (σ.pos x)
    simp [g]
  linarith only [m,y,zle]

theorem eighth (u : ∀ x v, 0 ≤ F x v) (pn : 0 ≤ δ)
    (h : pr σ (fun x => P x ∧ z μ F x < 1-δ) ≤ ε)
    (t : Against σ P (total μ F B) c e) (p : 0 ≤ A)
    (cap : ∀ x, 0 ≤ W x ∧ W x ≤ A) (big : exp (-d)/2 < avg σ W P)
    (slack : δ + c ≤ 1/2) (fee : A*(ε+e) ≤ exp (-d)/8) :
    exp (-d)/8 < joint σ μ W P F B := by
  have j := integral u pn h t p cap
  have m := mul_le_mul_of_nonneg_right slack (avg_pos σ (fun x => (cap x).1) P)
  linarith only [m,j,big,fee]

#print axioms joint_eq
#print axioms integral
#print axioms eighth
end Bounds562.Star.Attach
