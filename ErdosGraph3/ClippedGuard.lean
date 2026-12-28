import ErdosGraph3.ClippedMotion

/-!
# A common exponential bound

Each change is controlled by a bounded mean-zero part plus a deterministic
allowance. This handles both a lower test for the score and upper tests
for weighted red edges.
-/

noncomputable section
namespace Bounds567.Packing.Clipped
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type*} {B : Finset V} {G : SimpleGraph V}
  {n D k M a : ℝ} {d t : ℕ} {w u : V → ℝ} {P : Law B} {z i j : V}

def test (n D k M a : ℝ) (i : ℕ) (value : ℝ) :=
  exp (a/n*value - (i:ℝ)*fee n D k M a)

lemma test_guard (b : Board G B n D k) (q : Margin n D k M a d t)
    {i j : ℕ} (inc : i+1 ≤ j) {value : ℝ} {f g : V → ℝ}
    (avg : P.avg f = 0) (bound : ∀ z ∈ B, |f z| ≤ 8*D*M^3)
    (step : ∀ z ∈ B, g z - value ≤ f z + (rowTax D M + pairTax n D k M)) :
    P.avg (fun z => test n D k M a j (g z)) ≤ test n D k M a i value := by
  have ap := (div_pos q.ap b.np).le
  have cap (z : V) (hz : z ∈ B) : |a/n * f z| ≤ jump n D M a := by
    rw [abs_mul,abs_of_nonneg ap]
    exact mul_le_mul_of_nonneg_left (bound _ hz) ap
  have mean : P.avg (fun z => a/n*f z) = 0 := by rw [P.mul,avg,mul_zero]
  have small (z : V) (hz : z ∈ B) : a/n*f z ≤ 1 :=
    (le_abs_self _).trans ((cap z hz).trans q.step)
  have risk : P.avg (fun z => (a/n*f z)^2) ≤ jump n D M a ^ 2 := by
    apply P.le_const
    intro z hz
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (cap _ hz) 2
  unfold test
  apply Law.pay (P.exponent small mean risk)
  intro z hz
  have e : (i:ℝ)+1 ≤ j := by exact_mod_cast inc
  have discount := mul_le_mul_of_nonneg_right e (q.nonneg b).2.2
  linarith only [discount,mul_le_mul_of_nonneg_left (step z hz) ap,
    show fee n D k M a = jump n D M a ^ 2 + a/n*(rowTax D M + pairTax n D k M) from rfl]

lemma test_limit (b : Board G B n D k) (q : Margin n D k M a d t)
    {i : ℕ} {value : ℝ} (lo : i ≤ 2*d) (small : test n D k M a i value ≤ (t:ℝ)*(1+t)) :
    value ≤ n/4 := by
  have e := Real.exp_le_exp.mp (small.trans q.tests)
  have u : (i:ℝ) ≤ 2*d := by exact_mod_cast lo
  have v : a/n*value ≤ a/4 := by
    linarith only [e,q.drift,mul_le_mul_of_nonneg_right u (q.nonneg b).2.2]
  rw [div_mul_eq_mul_div,div_le_iff₀ b.np] at v
  apply le_of_mul_le_mul_left _ q.ap
  linarith only [v]

#print axioms test_guard
#print axioms test_limit
end Bounds567.Packing.Clipped
