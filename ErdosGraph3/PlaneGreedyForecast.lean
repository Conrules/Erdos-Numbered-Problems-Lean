import ErdosGraph3.PlaneGreedyTransition

/-!
# Weights for the remaining steps

With k decisions still to make, a saturated block has
weight at least (1+β)^k. This sharper bound on earlier
saturation keeps the accumulated error bounded.
-/

noncomputable section
namespace Bounds1159.Greedy
open Finset Filter Real
open scoped Classical

variable {P L : Type} {A : L → Finset P} {i j : L} {S T Q : Finset P} {a : P}
  {n k m H : ℕ} {α β x y z u v : ℝ} {f g : ℕ → ℝ}

variable {F : ℕ → ℕ → ℝ}

structure Forecast (H : ℕ) (β : ℝ) (F : ℕ → ℕ → ℝ) : Prop where
  terminal : Terminal H (F 0)
  next_eq : ∀ k, F (k+1) = advance β (F k)
  nn : ∀ k s, 0 ≤ F k s
  mono : ∀ k, Monotone (F k)
  high : ∀ k s, H ≤ s → (1+β)^k ≤ F k s

variable [Fintype L]

def within (A : L → Finset P) (S : Finset P) (F : ℕ → ℕ → ℝ)
    (n k : ℕ) (β u : ℝ) :=
  (score A (F k) u S - 2*n)*(1+β)^k ≤ n

lemma within.bound (b : within A S F n k β u) (a : 0 ≤ β) :
    score A (F k) u S ≤ 3*n := by
  by_cases w : score A (F k) u S ≤ 2*n
  · linarith
  have g : 1 ≤ (1+β)^k := one_le_pow₀ (by linarith)
  have l := mul_le_mul_of_nonneg_left g (sub_nonneg.mpr (le_of_not_ge w))
  unfold within at b
  linarith

lemma within.parts (b : within A S F n k β u) (a : 0 ≤ β)
    (w : Forecast H β F) (v : 0 ≤ u) :
    u*holes A S ≤ 3*n ∧ 16*(saturated A H S).card*(1+β)^k ≤ 3*n := by
  have y := b.bound a
  have c := count_sat (w.nn k) (w.high k) A S
  unfold score at y
  exact ⟨by linarith [potential_nn (w.nn k) A S],
    by linarith [mul_nonneg v (holes_nn A S)]⟩
#print axioms within.bound
#print axioms within.parts
end Bounds1159.Greedy
