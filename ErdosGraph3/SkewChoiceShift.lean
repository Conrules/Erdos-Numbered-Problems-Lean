import ErdosGraph3.SkewDensityThreshold

/-!
# The cost of sampling distinct vertices

For n ≥ 4t² the finite population correction costs at most
a factor two, even when t vertices are all drawn on one side.
-/

noncomputable section
namespace Bounds563.Select
open Finset SimpleGraph Real Bounds563
open scoped Classical Nat

variable {V : Type} {G : SimpleGraph V} {X Y S T U P Q A B : Finset V} {x y : V}
  {a b k j m n r s t w : ℕ} {α β c d p q u v z : ℝ}

def half (n : ℕ) := (n-1)/2

lemma shift (h : 0 < n) (p : 4*t^2 ≤ n) :
    n^t ≤ 2 * (2*(half n+1-t))^t := by
  have a : (0:ℝ) < n := by exact_mod_cast h
  have u : 4*(t:ℝ)^2 ≤ n := by exact_mod_cast p
  have b : 2*t ≤ n := by
    have := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) t
    omega
  have j : 2*(t:ℝ) ≤ n := by exact_mod_cast b
  let x := (2:ℝ)*t/n
  have g : x ≤ 1 := (div_le_one a).mpr j
  have l : 2*(t:ℝ)*x ≤ 1 := by
    rw [show x = 2*(t:ℝ)/n from rfl,←mul_div_assoc,div_le_one a]
    linarith only [u]
  have v := one_add_mul_le_pow (show (-2:ℝ) ≤ -x by linarith) t
  have f : (n:ℝ)*(1 + -x) ≤ 2*((half n+1-t:ℕ):ℝ) := by
    rw [mul_add,mul_neg,show (n:ℝ)*x = 2*t from mul_div_cancel₀ _ a.ne']
    have e : n ≤ 2*(half n+1-t) + 2*t := by unfold half;omega
    have y : (n:ℝ) ≤ 2*((half n+1-t:ℕ):ℝ)+2*t := by exact_mod_cast e
    linarith
  have q := pow_le_pow_left₀ (mul_nonneg a.le (by linarith)) f t
  rw [mul_pow] at q
  have r : (n:ℝ)^t ≤ 2 * (2*((half n+1-t:ℕ):ℝ))^t := by
    linarith only [q,mul_le_mul_of_nonneg_left (show 1 ≤ 2*(1 + -x)^t by linarith only [v,l])
      (pow_nonneg a.le t)]
  exact_mod_cast r
#print axioms shift
end Bounds563.Select
