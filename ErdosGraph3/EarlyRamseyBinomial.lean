import ErdosGraph3.EarlyRamseySize

/-!
# Tracking the small side of the graph Ramsey bound

For n = 2^s a the number of stabilized vertices per label
is at most 2^((s+3)a). The dependence on s in the exponent
matters when the number of tested levels stays fixed.
-/

noncomputable section
namespace Bounds562.Early
open Finset Bounds86 Real Split
open scoped Classical

variable {s i j n q C N t : ℕ} {L R D H : ℝ} {P : Plan s L}

lemma one_term {x : ℝ} (h : 0 ≤ x) (e : i ≤ n) :
    x^i * (n.choose i:ℝ) ≤ (x+1)^n := by
  rw [add_pow]
  simpa only [one_pow,mul_one] using single_le_sum (s := range (n+1))
    (f := fun j => x^j * (1:ℝ)^(n-j) * (n.choose j:ℝ))
    (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le e))

lemma multiple (a b : ℕ) (h : 1 ≤ b) : (a*b).choose a ≤ (4*b)^a := by
  let x := (b:ℝ)⁻¹
  have p : 0 < x := by unfold x; positivity
  have l := one_term p.le (Nat.le_mul_of_pos_right a h)
  have u : (x+1)^(a*b) ≤ (4:ℝ)^a := by
    refine (pow_le_pow_left₀ (by positivity) (add_one_le_exp x) (a*b)).trans ?_
    rw [←exp_nat_mul,Nat.cast_mul,mul_assoc,show (b:ℝ)*x = 1 by
      exact mul_inv_cancel₀ (by positivity),mul_one]
    have g : exp (a:ℝ) = exp 1 ^ a := by rw [←exp_nat_mul,mul_one]
    rw [g]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith only [exp_one_lt_three]) _
  have t := l.trans u
  rw [mul_comm] at t
  unfold x at t
  rw [inv_pow,←div_eq_mul_inv,div_le_iff₀ (by positivity),←mul_pow] at t
  exact_mod_cast t

lemma asymmetric (a s : ℕ) : (a+a*2^s).choose a ≤ 2^((s+3)*a) := by
  have v := multiple a (1+2^s) (Nat.le_add_right _ _)
  rw [mul_add,mul_one] at v
  rw [pow_mul]
  apply v.trans
  apply Nat.pow_le_pow_left
  have l : 1 ≤ (2:ℕ)^s := one_le_pow₀ (by decide)
  rw [pow_add]
  omega

theorem graph_length (j s q : ℕ) : length q (2^j) (2^(j+s)) ≤ q*2^((s+3)*2^j) := by
  rw [length,pow_add 2 j s]
  exact Nat.mul_le_mul_left _ (asymmetric _ _)

#print axioms multiple
#print axioms asymmetric
#print axioms graph_length
end Bounds562.Early
