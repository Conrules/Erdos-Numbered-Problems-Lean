import ErdosGraph3.StarCopiesCubic

/-!
# Quadratic tolerance at logarithmic extra moment cost

Taking q three times the maximum depth gives tolerance 12n²b.
The moment is now O(log(2n)(R + log(2n))) for R ≥ 0.
No requirement on the log cap enters the choice of moment.
-/

noncomputable section
namespace Bounds562.Star.Copies
open Finset Real Split
open scoped Classical

variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
  {μ : Law V} {σ : Law X} {τ : Law Y}
  {a b c d e H L M R q δ η : ℝ} {k m n p : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I] {E D : Finset I}
  {S : I → Law X} {F : I → X → V → ℝ}

def tune (n : ℕ) : ℝ := 3*((Nat.log 2 n:ℝ)+1)

lemma tuned (m : ℕ) (h : 0 < q) (y : 3*m ≤ q) :
    (4+3/q)^m ≤ (3/2:ℝ)*((2:ℝ)^m)^2 := by
  have u : 4+3/q ≤ exp (3/(4*q))*4 := by
    have s := mul_le_mul_of_nonneg_right (add_one_le_exp (3/(4*q))) (show (0:ℝ) ≤ 4 by norm_num)
    exact le_trans (by field_simp; linarith) s
  have x : (m:ℝ)*(3/(4*q)) ≤ 1/4 := by
    rw [←mul_div_assoc]
    field_simp
    linarith only [y]
  refine (pow_le_pow_left₀ (by positivity) u m).trans ?_
  rw [mul_pow,←exp_nat_mul,←pow_mul,mul_comm m,pow_mul,show (2:ℝ)^2=4 by norm_num]
  exact mul_le_mul_of_nonneg_right (by
    linarith only [exp_cut zero_lt_one le_rfl x]) (by positivity)

lemma quadratic (d : 0 < n) (v : 0 ≤ b) :
    radius (tune n) (Nat.log 2 n+1) b ≤ 12*(n:ℝ)^2*b := by
  have i : (2:ℝ)^(Nat.log 2 n+1) ≤ 2*n := by
    exact_mod_cast (show (2:ℕ)^(Nat.log 2 n+1) ≤ 2*n from (pad_interval n d).2)
  have t := tuned (Nat.log 2 n+1) (q := tune n) (by unfold tune; positivity)
    (by simp [tune])
  exact mul_le_mul_of_nonneg_right
    (by linarith only [t,pow_le_pow_left₀ (by positivity) i 2]) v

theorem Suite.quadratic_bound (t : Suite μ S F n L b H) (v : 0 < b) (l : b ≤ 1)
    (d : 0 < n) (y : price (tune n) n L b R ≤ H) :
    pr (productLaw S) (exception μ (kernel F) (large μ F b) b (12*(n:ℝ)^2*b)) ≤ exp (-R) :=
  t.general (by unfold tune; positivity) v l d (pad_interval n d).1 y (quadratic d v.le)

#print axioms tuned
#print axioms Suite.quadratic_bound
end Bounds562.Star.Copies
