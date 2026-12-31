import ErdosGraph3.PlaneWeightsSeed
import ErdosGraph3.PlaneGreedyForecast

/-!
# Bernoulli averaging and early saturation

One more step replaces the current weight at s by a
convex combination of the weights at s and s+1. Above
H this multiplies it by exactly 1+β.
-/

noncomputable section
namespace Bounds1159.Greedy
open Finset Filter Real
open scoped Classical

variable {α β t x y z : ℝ} {n k m d s H : ℕ} {f : ℕ → ℝ}

def walk (β : ℝ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => f
  | k+1 => advance β (walk β f k)

lemma walk_add (β : ℝ) (f : ℕ → ℝ) (k s : ℕ) :
    walk β f (k+1) s = (1-β)*walk β f k s + β*walk β f k (s+1) := by
  rw [walk,advance,diff]
  ring

lemma walk_nn (a : 0 ≤ β) (b : β ≤ 1) (u : ∀ s, 0 ≤ f s) (k s : ℕ) :
    0 ≤ walk β f k s := by
  induction k generalizing s with
  | zero => exact u s
  | succ k ih =>
    rw [walk_add]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr b) (ih _)) (mul_nonneg a (ih _))

lemma walk_mono (a : 0 ≤ β) (b : β ≤ 1) (u : Monotone f) (k : ℕ) :
    Monotone (walk β f k) := by
  induction k with
  | zero => exact u
  | succ k ih =>
    intro i j t
    rw [walk_add,walk_add]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih t) (sub_nonneg.mpr b))
      (mul_le_mul_of_nonneg_left (ih (Nat.succ_le_succ t)) a)

lemma walk_high (β : ℝ) (k : ℕ) (h : H ≤ s) :
    walk β (seed H) k s = (1+β)^k * (2^s/2^H) := by
  induction k generalizing s with
  | zero => simpa only [walk,pow_zero,one_mul] using seed_high h
  | succ k ih =>
    rw [walk_add,ih h,ih (Nat.le_succ_of_le h),pow_succ (2:ℝ),pow_succ (1+β)]
    ring

theorem forecast (a : 0 ≤ β) (b : β ≤ 1) (h : 2 ≤ H) :
    Forecast H β (walk β (seed H)) := by
  refine ⟨terminal h,fun _ => rfl,walk_nn a b (seed_nn _),walk_mono a b (terminal h).mono,?_⟩
  intro k s l
  have e := (terminal h).high _ l
  rw [seed_high l] at e
  rw [walk_high β k l]
  exact le_mul_of_one_le_right (by positivity) e
#print axioms walk_high
#print axioms forecast
end Bounds1159.Greedy
