import ErdosGraph3.PackTests

/-!
# Reading the budget

The total discounted cost is at most t(n+1). No unplaced row whose
already placed degree is at most d can trigger an exponential test.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type*} {B : Finset V} {G : SimpleGraph V}
  {n D J M a : ℝ} {d t : ℕ} {w : V → ℝ} {P : Law B} {U : Finset V}

lemma initial_price (host : Host G B n D J) (q : Room n D J M a d t) :
    price G B n D J M a 0 (fun _ => 1) ≤ n + 1 := by
  have p := host.pos
  have dp := host.dp
  have ap := q.ap
  have full : mass B (fun _ => 1) = n := by simp [mass,host.size]
  unfold price energy
  rw [Nat.cast_zero,neg_zero,zero_mul,exp_zero,one_mul,full,div_mul_cancel₀ _ p.ne',
    add_neg_cancel,exp_zero,add_comm]
  apply add_le_add_left
  calc
    _ ≤ ∑ _v ∈ B, (1 : ℝ) := by
      apply sum_le_sum
      intro v hv
      have e : mass (near G B v) (fun _ => 1) ≤ D := by
        simpa [mass,deg] using host.red v hv
      apply Real.exp_le_one_iff.mpr
      have u := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ a/D)
      rw [div_mul_cancel₀ _ dp.ne'] at u
      linarith
    _ = n := by simp [host.size]

lemma energy_test_exp (host : Host G B n D J) (q : Room n D J M a d t)
    {j : ℕ} (cap : j ≤ d)
    (good : price G B n D J M a j w ≤ exp (a/8))
    (z : ℝ) (part : exp z ≤ energy G B n D a w) : z ≤ a/4 := by
  have e : exp (-(j:ℝ)*cost n J M a + z) ≤ exp (a/8) := by
    rw [Real.exp_add]
    exact (mul_le_mul_of_nonneg_left part (exp_pos _).le).trans good
  have c : 0 ≤ cost n J M a := by
    have p := host.pos
    have r := host.jp
    have m := q.mp
    unfold cost
    positivity
  linarith only [Real.exp_le_exp.mp e,q.discount host.pos,
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) c]

lemma balance_exp (host : Host G B n D J) (q : Room n D J M a d t)
    {j : ℕ} (cap : j ≤ d) (good : price G B n D J M a j w ≤ exp (a/8)) :
    Balanced G B n D w := by
  have e := energy_test_exp host q cap good
  constructor
  · have r := e (a + -a/n * mass B w)
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => (exp_pos _).le))
    have g := mul_le_mul_of_nonneg_right r host.pos.le
    rw [add_mul,mul_right_comm (-a/n),div_mul_cancel₀ _ host.pos.ne'] at g
    apply le_of_mul_le_mul_left _ q.ap
    linarith only [g]
  · intro v hv
    have s : exp (-a + a/D * mass (near G B v) w) ≤ energy G B n D a w := by
      unfold energy
      apply le_add_of_nonneg_of_le (exp_pos _).le
      exact single_le_sum (f := fun u => exp (-a + a/D * mass (near G B u) w))
        (fun _ _ => (exp_pos _).le) hv
    have g := mul_le_mul_of_nonneg_right (e _ s) host.dp.le
    rw [add_mul,mul_right_comm (a/D),div_mul_cancel₀ _ host.dp.ne'] at g
    apply le_of_mul_le_mul_left _ q.ap
    linarith only [g,mul_pos q.ap host.dp]

lemma energy_test (host : Host G B n D J) (q : Room n D J M a d t)
    {j : ℕ} (cap : j ≤ d)
    (good : price G B n D J M a j w ≤ (t:ℝ)*(n+1))
    (z : ℝ) (part : exp z ≤ energy G B n D a w) : z ≤ a/4 := by
  exact energy_test_exp host q cap (good.trans q.count) z part

lemma balance (host : Host G B n D J) (q : Room n D J M a d t)
    {j : ℕ} (cap : j ≤ d) (good : price G B n D J M a j w ≤ (t:ℝ)*(n+1)) :
    Balanced G B n D w := by
  exact balance_exp host q cap (good.trans q.count)

#print axioms initial_price
#print axioms balance
end Bounds567.Packing
