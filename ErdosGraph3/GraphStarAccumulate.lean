import ErdosGraph3.GraphStarPeel

/-!
# Relative errors with an additive exception

For a nonnegative old weight M and an incoming factor Z,
keep the relative tolerance against the mean of M. Only the
exceptional part pays the full product of the two caps.
-/

noncomputable section
namespace Bounds562.Star.Graph
open Finset Real Split
open scoped Classical

variable {X : Type} [Fintype X] {μ : Law X} {M Z : X → ℝ}
  {L H R δ ε b a c d e A B f g h : ℝ} {n k : ℕ}

lemma abs_mean (μ : Law X) (M : X → ℝ) : |mean μ M| ≤ mean μ (fun x => |M x|) := by
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  exact le_of_eq (sum_congr rfl fun x _ => by rw [abs_mul,abs_of_nonneg (μ.pos x)])

theorem step_bound (μ : Law X) (u : 0 ≤ a) (v : 1 ≤ B) (w : 0 ≤ A)
    (p : ∀ x, 0 ≤ M x ∧ M x ≤ A) (q : ∀ x, 0 ≤ Z x ∧ Z x ≤ B)
    (t : pr μ (fun x => a < |Z x - 1|) ≤ e) :
    |mean μ (fun x => M x * Z x) - mean μ M| ≤ a*mean μ M + A*B*e := by
  have l : ∀ x, |M x * Z x - M x| ≤ a * M x + A * B * ind (a < |Z x - 1|) := by
    intro x
    rw [←mul_sub_one,abs_mul,abs_of_nonneg (p x).1]
    by_cases r : a < |Z x - 1|
    · rw [show ind (a < |Z x - 1|) = 1 from if_pos r,mul_one]
      have s : |Z x - 1| ≤ B := by
        rw [abs_le]
        constructor <;> linarith only [v,(q x).1,(q x).2]
      exact le_add_of_nonneg_of_le (mul_nonneg u (p x).1)
        (mul_le_mul (p x).2 s (abs_nonneg _) w)
    rw [show ind (a < |Z x - 1|) = 0 from if_neg r,mul_zero,add_zero,mul_comm]
    exact mul_le_mul_of_nonneg_right (le_of_not_gt r) (p x).1
  rw [←mean_sub]
  refine (abs_mean _ _).trans ((mean_mono μ l).trans ?_)
  rw [mean_add,left,left,←event]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left t (mul_nonneg w (zero_le_one.trans v)))

def error (k : ℕ) (a e f : ℝ) := ((1+a)^k-1)*f + k*(1+a)^k*e

theorem accrue (u : 0 ≤ a) (v : 0 ≤ e) (j : |g-f| ≤ error k a e f)
    (l : |h-g| ≤ a*g+e) : |h-f| ≤ error (k+1) a e f := by
  have y := mul_le_mul_of_nonneg_left ((le_abs_self (g-f)).trans j) u
  have r := abs_sub_le h g f
  have t := one_le_pow₀ (n := k+1) (le_add_of_nonneg_right u : 1 ≤ 1+a)
  have p := mul_le_mul_of_nonneg_right t v
  unfold error at *
  rw [Nat.cast_add,Nat.cast_one,pow_succ]
  rw [pow_succ] at p
  linarith only [p,l,r,y,j]

#print axioms step_bound
#print axioms accrue
end Bounds562.Star.Graph
