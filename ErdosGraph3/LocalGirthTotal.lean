import ErdosGraph3.LocalGirthFan

/-!
# Average number of non-returning walks

Sum the local log bound, iterate, then use another tangent
inequality to recover a lower bound on the arithmetic mean.
See Alon, Hoory and Linial and the entropy approach in
https://arxiv.org/abs/1011.1058 .
-/

noncomputable section
namespace Bounds667.Growth
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u w : V} {n N m k p q r t a b d i j : ℕ}

def totalLog (G : SimpleGraph V) (S : Finset V) (k : ℕ) :=
  ∑ x ∈ S, ∑ y ∈ near G S x, log (walks G S k x y)

def total (G : SimpleGraph V) (S : Finset V) (k : ℕ) :=
  ∑ x ∈ S, ∑ y ∈ near G S x, (walks G S k x y:ℝ)

lemma growth (f : Floor G S 2) (s : S.Nonempty) (k : ℕ) :
    mass G S * log (avg G S - 1) + totalLog G S k ≤ totalLog G S (k+1) := by
  have t := sum_le_sum (s := S) fun y i => income f i k
  rw [sum_add_distrib] at t
  unfold totalLog
  rw [reverse G S (fun x y => log (walks G S (k+1) x y))]
  exact le_trans (add_le_add (entropy_mean f s) le_rfl) t

lemma factor_pos (f : Floor G S 2) (s : S.Nonempty) : 0 < avg G S - 1 :=
  sub_pos.mpr (lt_of_lt_of_le (by norm_num) (avg_two f s))

theorem log_estimate (f : Floor G S 2) (s : S.Nonempty) (k : ℕ) :
    mass G S * log ((avg G S - 1)^k) ≤ totalLog G S k := by
  induction k with
  | zero => simp [totalLog, walks]
  | succ k ih =>
    rw [pow_succ,log_mul (pow_pos (factor_pos f s) _).ne' (factor_pos f s).ne',mul_add,add_comm]
    exact le_trans (add_le_add le_rfl ih) (growth f s k)

lemma const_sum (G : SimpleGraph V) (S : Finset V) (r : ℝ) :
    (∑ x ∈ S, ∑ _ ∈ near G S x, r) = mass G S * r := by
  simp only [sum_const,nsmul_eq_mul,mass,deg,sum_mul]

theorem total_bound (f : Floor G S 2) (s : S.Nonempty) (k : ℕ) :
    mass G S * (avg G S - 1)^k ≤ total G S k := by
  let b := (avg G S - 1)^k
  have i : 0 < b := pow_pos (factor_pos f s) k
  have t := sum_le_sum (s := S) fun x l =>
    sum_le_sum (s := near G S x) fun _ j => log_tangent
      (Nat.cast_pos.mpr (walks_pos f l (mem_near.mp j).1 (mem_near.mp j).2 k)) i
  simp only [sum_sub_distrib,← Finset.sum_div,const_sum,mul_one] at t
  change totalLog G S k - mass G S * log b ≤ total G S k / b - mass G S at t
  have a := (sub_nonneg.mpr (log_estimate f s k)).trans t
  exact (le_div_iff₀ i).mp (sub_nonneg.mp a)
#print axioms growth
#print axioms factor_pos
#print axioms log_estimate
#print axioms total_bound
end Bounds667.Growth
