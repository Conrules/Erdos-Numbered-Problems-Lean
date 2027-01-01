import ErdosGraph3.ChromaLocalCost
import ErdosGraph3.GapSpencerSix

/-!
# The cost of exceptional pairs in the local lemma

If a clique calculation allows L vertices after two fixed
vertices are removed, shrinking L by exp(−2d log n/(n−2))
absorbs the entire extra pattern count.
-/

noncomputable section
namespace Bounds87.Dense
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

open RamseyGaps.Spencer

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B U : Finset V} {x y : V} {n k m N j t d b : ℕ} {a c p q z ε : ℝ}

def loss (n d : ℕ) := 2*(d:ℝ)*log n / (n-2:ℕ)

lemma power (p : 3 ≤ n) : (exp (loss n d))^(n-2) = (n:ℝ)^(2*d) := by
  have z : 0 < ((n-2:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have t : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [← exp_nat_mul,loss,mul_div_cancel₀ _ z.ne',
    show 2*(d:ℝ) = ((2*d:ℕ):ℝ) by push_cast;rfl,exp_nat_mul,exp_log t]

lemma compensate (p : 3 ≤ n) (h : ((N-2:ℕ):ℝ) ≤ a * exp (-loss n d)) :
    ((N-2).choose (n-2):ℝ) * (n:ℝ)^(2*d) ≤ a^(n-2)/(↑(n-2).factorial:ℝ) := by
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)] at h
  refine (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div (α := ℝ) _ _)
    (by positivity : 0 ≤ (n:ℝ)^(2*d))).trans ?_
  rw [div_mul_eq_mul_div,← power p,← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h _) (by positivity)

variable [Fintype V]

theorem criterion (e : Fintype.card V = n) (u : n.choose 2 ≤ #G.edgeFinset + d)
    (p : 3 ≤ n) (l : 4 ≤ a) (r : a < n) (w : correction n ≤ a)
    (h : ((N-2:ℕ):ℝ) ≤ scale n * (n-a) * exp (-loss n d)) :
    N < diagonalGraphRamsey G := by
  have c : 2*(n.choose 2:ℝ) ≤ (n:ℝ)^2 := by
    rw [Nat.cast_choose_two]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  apply local_bound e u p
  refine le_trans ?_ (power_budget p l r w)
  rw [show exp 1*(n.choose 2:ℝ)*((N-2).choose (n-2):ℝ)*(2*(n:ℝ)^(2*d)) =
      exp 1*(2*(n.choose 2:ℝ))*(((N-2).choose (n-2):ℝ)*(n:ℝ)^(2*d)) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left c (exp_pos 1).le) (compensate p h)
    (by positivity) (by positivity)

#print axioms power
#print axioms compensate
#print axioms criterion
end Bounds87.Dense
