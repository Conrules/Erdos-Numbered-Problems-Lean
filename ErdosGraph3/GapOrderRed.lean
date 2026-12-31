import ErdosGraph3.GapBiasedOff
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Bounds

/-!
# The cost of a short clique

Take red weight 1 and blue weight 2x. The identity
2 (choose(s,2) − 1) = (s+1)(s−2) makes the natural range
N² ≤ x^(s+1) accessible for every s ≥ 3.
-/

noncomputable section
namespace RamseyGaps.Orders
open Finset Filter Real
open scoped Classical

variable {k l m n s t N : ℕ} {x y z r : ℝ}

lemma index (k : ℕ) (p : 2 ≤ k) :
    2*(k.choose 2-1) = (k+1)*(k-2) := by
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (show 1 ≤ k.choose 2 from Nat.choose_pos p),
    Nat.cast_sub p,Nat.cast_add,Nat.cast_choose_two]
  push_cast
  ring

lemma crude (N k : ℕ) : ((N-2).choose k : ℝ) ≤ (N:ℝ)^k := by
  exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) k)

lemma red (p : 3 ≤ s) (a : 2 ≤ x) (l : (N:ℝ)^2 ≤ x^(s+1)) :
    4*((N-2).choose (s-2):ℝ) ≤ (2*x+1/2)^(s.choose 2-1) := by
  have v : 0 < x := by linarith
  have c : 3 ≤ s.choose 2 :=
    (show 3 ≤ Nat.choose 3 2 by decide).trans (Nat.choose_le_choose _ p)
  have u : (N:ℝ)^(s-2) ≤ x^(s.choose 2-1) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [←pow_mul,←pow_mul,Nat.mul_comm (s-2),Nat.mul_comm (s.choose 2-1),
      index s (by omega),pow_mul,pow_mul]
    exact pow_le_pow_left₀ (by positivity) l _
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity : 0 ≤ 2*x)
    (by linarith : 2*x ≤ 2*x+1/2) (s.choose 2-1))
  rw [mul_pow,show (4:ℝ) = 2^2 by norm_num]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 2 ≤ s.choose 2-1 by omega)) ((crude _ _).trans u) (by positivity) (by positivity)
#print axioms index
#print axioms red
end RamseyGaps.Orders
