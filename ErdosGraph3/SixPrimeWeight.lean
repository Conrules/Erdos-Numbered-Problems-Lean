import ErdosGraph3.SixPrimeMass

/-!
# Chebyshev's thirty-term period

The integral weight is in [0,1] and equals one on 1,…,5.
Use a common cutoff to implement the factorial ratio
(30m)! m! / ((15m)! (10m)! (6m)!).
-/

noncomputable section
namespace Bounds766.Interval
open Finset Real Chebyshev Filter
open ArithmeticFunction hiding log id
open scoped Classical

variable {m n d N : ℕ}

def weight (n : ℕ) : ℝ :=
  (n:ℝ) + (↑(n/30):ℝ) - ↑(n/2) - ↑(n/3) - ↑(n/5)

lemma weight_bounds (n : ℕ) : 0 ≤ weight n ∧ weight n ≤ 1 := by
  have l : n/2+n/3+n/5 ≤ n+n/30 := by omega
  have u : n+n/30 ≤ 1+(n/2+n/3+n/5) := by omega
  have ll : (↑(n/2):ℝ)+↑(n/3)+↑(n/5) ≤ n+↑(n/30) := by exact_mod_cast l
  have uu : (n:ℝ)+↑(n/30) ≤ 1+(↑(n/2)+↑(n/3)+↑(n/5)) := by exact_mod_cast u
  unfold weight
  constructor <;> linarith only [ll,uu]

lemma weight_one (a : 0 < n) (b : n < 6) : weight n = 1 := by
  have h : n+n/30 = 1+(n/2+n/3+n/5) := by omega
  have u : (n:ℝ)+↑(n/30) = 1+(↑(n/2)+↑(n/3)+↑(n/5)) := by exact_mod_cast h
  unfold weight
  linarith only [u]

lemma change_div (d a : ℕ) : (n/d)/a = (n/a)/d := by
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]

def Q (m : ℕ) := L (30*m) + L m - L (15*m) - L (10*m) - L (6*m)

theorem q_sum (m : ℕ) :
    Q m = ∑ d ∈ Ioc 0 (30*m), weight (30*m/d) * Λ d := by
  rw [Q,mass (le_refl (30*m)),mass (show m ≤ 30*m by omega),
    mass (show 15*m ≤ 30*m by omega),mass (show 10*m ≤ 30*m by omega),
    mass (show 6*m ≤ 30*m by omega),← sum_add_distrib,← sum_sub_distrib,
    ← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  have e : 30*m/30 = m := by omega
  have a : 30*m/2 = 15*m := by omega
  have b : 30*m/3 = 10*m := by omega
  have c : 30*m/5 = 6*m := by omega
  rw [weight,change_div d 30,change_div d 2,change_div d 3,change_div d 5,e,a,b,c]
  ring

theorem lower_psi (m : ℕ) : Q m ≤ ψ (30*m:ℕ) := by
  rw [q_sum,psi,Nat.floor_natCast]
  exact sum_le_sum fun d _ => mul_le_of_le_one_left (by simp) (weight_bounds _).2

theorem upper_psi (m : ℕ) : ψ (30*m:ℕ) ≤ Q m + ψ (5*m:ℕ) := by
  rw [q_sum,psi_sum (show 5*m ≤ 30*m by omega),psi,Nat.floor_natCast,← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  obtain ⟨a,b⟩ := mem_Ioc.mp hd
  by_cases h : d ≤ 5*m
  · rw [if_pos h]
    exact le_add_of_nonneg_left (mul_nonneg (weight_bounds _).1 (by simp))
  have u : 0 < 30*m/d := Nat.div_pos b a
  have v : 30*m/d < 6 := (Nat.div_lt_iff_lt_mul a).mpr (by omega)
  rw [if_neg h,weight_one u v,one_mul,add_zero]

#print axioms weight_bounds
#print axioms q_sum
#print axioms lower_psi
#print axioms upper_psi
end Bounds766.Interval
