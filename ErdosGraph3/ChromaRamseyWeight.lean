import ErdosGraph3.ChromaRamseySurplus

/-!
# Recovering a fixed fraction of the logarithmic gap

For m fixed, at least the fraction 3/(28F(m)+3) of
the logarithmic gap above a shifted first moment bound
is recovered. No assumption on the asymptotic growth
rate of the diagonal Ramsey numbers is needed.
-/

noncomputable section
namespace Bounds87
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B : Finset V} {x y : V} {n k m l r t d b : ℕ} {a c p q ε : ℝ}

open Stable

def weight (m : ℕ) : ℝ := 3/(28*(factor m:ℝ)+3)
def start (k : ℕ) : ℝ := ((k:ℝ)-1)/2 - 1/(k+1)

lemma weight_pos (m : ℕ) : 0 < weight m := by unfold weight;positivity

lemma weight_lt (v : 64 ≤ m) : weight m < 1 := by
  unfold weight
  have p := Nat.cast_pos (α := ℝ) |>.mpr (factor_pos v)
  rw [div_lt_iff₀ (by positivity)]
  linarith only [p]

variable [Fintype V]

theorem choose_gain (u : ¬ Bounds627.Paint G S k) (v : 64 ≤ m) (w : 4 * #S ≤ m*k) :
    ∃ d : ℕ, k+1 ≤ G.cliqueNum + factor m * (d+1) ∧
      baseLog k + d*(log 2/2) ≤ log (diagonalGraphRamsey G) := by
  let d := (k-G.cliqueNum)/factor m
  have z := Nat.lt_mul_div_succ (k-G.cliqueNum) (factor_pos v)
  change k-G.cliqueNum < factor m*(d+1) at z
  refine ⟨d,by omega,?_⟩
  by_cases b : G.cliqueNum ≤ k
  · have t : factor m*d ≤ k-G.cliqueNum := Nat.mul_div_le _ _
    exact improve u v w (by omega)
  have h : d = 0 := by simp [d,Nat.sub_eq_zero_of_le (by omega : k ≤ G.cliqueNum)]
  obtain ⟨U,_,g⟩ := critical_subset u
  rw [h,Nat.cast_zero,zero_mul,add_zero,baseLog,sub_mul,div_mul_eq_mul_div,
    div_mul_eq_mul_div,one_mul]
  linarith only [core_log g]

theorem linear_log (u : ¬ Bounds627.Paint G S k) (v : 64 ≤ m) (w : 4 * #S ≤ m*k)
    (p : 0 < G.cliqueNum) :
    start k * log 2 + weight m * (log (diag (k+1)) - start k * log 2)
      ≤ log (diagonalGraphRamsey G) := by
  obtain ⟨d,a,b⟩ := choose_gain u v w
  have t := log_clique p (Nat.succ_pos _) a
  push_cast at t
  have c := mul_le_mul_of_nonneg_left log_fee
    (by positivity : 0 ≤ (factor m:ℝ)*(d+1:ℝ))
  have e : baseLog k = start k * log 2 + log 2/2 := by unfold baseLog start;ring
  rw [e] at b
  have r := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) (factor m))
  rw [weight,div_mul_eq_mul_div,←le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  linarith only [r,t,c]

#print axioms weight_pos
#print axioms weight_lt
#print axioms choose_gain
#print axioms linear_log
end Bounds87
