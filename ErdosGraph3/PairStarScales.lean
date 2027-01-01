import ErdosGraph3.PairStarProduct

/-!
# Explicit odd moment and sharp exponent

The log cap L and log(1/b) enter the required sharp exponent
linearly. The odd moment is chosen independently of both. We
reserve a single error budget for all internal nodes and the
upper-tail test on the final tuple.
-/

noncomputable section
namespace Bounds562.Star
open Finset Real Split
open scoped Classical

variable {a b d c e L M A B H R δ ε η : ℝ} {p n m k : ℕ}

def reserve (n : ℕ) (R : ℝ) := R+n+4

def power (n : ℕ) (R : ℝ) : ℕ := 2*⌈(n:ℝ)^2*reserve n R⌉₊+1

def loss (n : ℕ) (L b : ℝ) := 2*n*L+1-log b

def budget (n : ℕ) (L b R : ℝ) :=
  ((power n R : ℝ)+1)*loss n L b + 4*n + reserve n R

lemma power_odd (n : ℕ) (R : ℝ) : Odd (power n R) := ⟨_,rfl⟩

lemma power_size (n : ℕ) (v : 0 ≤ R) :
    (power n R:ℝ) ≤ 2*(n:ℝ)^2*reserve n R+3 := by
  unfold power
  have t := Nat.ceil_lt_add_one (by unfold reserve; positivity :
    0 ≤ (n:ℝ)^2*reserve n R)
  push_cast
  linarith only [t]

lemma power_high (h : 1 ≤ n) (R : ℝ) :
    exp (-(power n R:ℝ)/(n:ℝ)^2) ≤ exp (-reserve n R) := by
  rw [exp_le_exp,div_le_iff₀ (by positivity),neg_mul,neg_le_neg_iff,mul_comm]
  unfold power
  have t := Nat.le_ceil ((n:ℝ)^2 * reserve n R)
  push_cast
  linarith only [t,Nat.cast_nonneg (α := ℝ) ⌈(n:ℝ)^2 * reserve n R⌉₊]

lemma loss_nonneg (n : ℕ) (v : 0 < b) (w : b ≤ 1) (h : 0 ≤ L) :
    0 ≤ loss n L b :=
  sub_nonneg.mpr ((log_nonpos v.le w).trans (by positivity))

lemma loss_cap (n : ℕ) (v : 0 < b) (h : 0 ≤ L) :
    (top n L+1)/b ≤ exp (loss n L b) := by
  rw [loss,exp_sub,exp_log v,exp_add,top]
  apply div_le_div_of_nonneg_right _ v.le
  have x := one_le_exp (by positivity : 0 ≤ 2*n*L)
  have y : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp 1]
  nlinarith only [x,y]

lemma noise_cap (n : ℕ) (v : 0 < b) (L H : ℝ) :
    noise n L H b ≤ exp (loss n L b + 4*n-H) := by
  rw [noise,loss,show 2*n*L+1-log b+4*n-H = (4*n+1)+(2*n*L-H)-log b by ring,
    exp_sub _ (log b),exp_log v,exp_add (4*n+1)]
  apply div_le_div_of_nonneg_right _ v.le
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (4*n+1)]) (exp_pos _).le

#print axioms power_size
#print axioms power_high
#print axioms loss_cap
#print axioms noise_cap
end Bounds562.Star
