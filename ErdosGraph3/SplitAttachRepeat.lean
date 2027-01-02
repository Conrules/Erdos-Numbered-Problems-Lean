import ErdosGraph3.SplitAttachIntegral

/-!
# Repeating a future at linear loss in the deficit

The weighted tuple of leaves is sampled only once. Conditional on
it, independent futures give a power of the retained density. The
tangent line at one lets the logarithmic rarity threshold d appear
just once, regardless of the number of futures.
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

variable {m : ℕ}

def many (σ : Law X) (μ : Law V) (W : X → ℝ) (P : X → Prop)
    (F : X → V → ℝ) (B : J → X → V → Prop) (m : ℕ) :=
  avg σ (fun x => W x * gain μ F B x ^ m) P

theorem tangent (h : ∀ x, 0 ≤ f x) (u : ∀ x, 0 ≤ W x) (σ : Law X) (P : X → Prop)
    (m : ℕ) :
    avg σ W P + m * (avg σ (fun x => W x * f x) P - avg σ W P) ≤
      avg σ (fun x => W x * (f x)^m) P := by
  unfold avg
  rw [← sum_sub_distrib,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases g : P x
  · simp only [if_pos g]
    have j := one_add_mul_le_pow (show (-2:ℝ) ≤ f x - 1 by linarith [h x]) m
    rw [add_sub_cancel] at j
    linarith only [mul_le_mul_of_nonneg_left j (mul_nonneg (σ.pos x) (u x))]
  simp [g]

theorem many_bound (u : ∀ x v, 0 ≤ F x v) (d : 0 ≤ δ)
    (h : pr σ (fun x => P x ∧ z μ F x < 1-δ) ≤ ε)
    (t : Against σ P (total μ F B) c e) (p : 0 ≤ A)
    (cap : ∀ x, 0 ≤ W x ∧ W x ≤ A) (m : ℕ) :
    (1-m*(δ+c))*avg σ W P - m*A*(ε+e) ≤ many σ μ W P F B m := by
  have j := integral u d h t p cap
  have r := mul_le_mul_of_nonneg_left j (Nat.cast_nonneg (α := ℝ) m)
  have l := tangent (fun x => avg_pos μ (u x) (safe B x)) (fun x => (cap x).1) σ P m
  unfold many gain
  unfold joint gain at r
  linarith only [r,l]

theorem repeated (u : ∀ x v, 0 ≤ F x v) (pn : 0 ≤ δ)
    (h : pr σ (fun x => P x ∧ z μ F x < 1-δ) ≤ ε)
    (t : Against σ P (total μ F B) c e) (p : 0 ≤ A)
    (cap : ∀ x, 0 ≤ W x ∧ W x ≤ A) (big : exp (-d)/2 < avg σ W P)
    (slack : m*(δ+c) ≤ 1/2) (fee : m*A*(ε+e) ≤ exp (-d)/8) :
    exp (-d)/8 < many σ μ W P F B m := by
  have j := many_bound u pn h t p cap m
  have v := mul_le_mul_of_nonneg_right slack (avg_pos σ (fun x => (cap x).1) P)
  linarith only [v,j,big,fee]

#print axioms many_bound
#print axioms repeated
end Bounds562.Star.Attach
