import ErdosGraph3.PiecesTwoTests
import ErdosGraph3.RareIterLinear

/-!
# Choosing the partner threshold under a quadratic clique hypothesis

For the H₅ case the cost of a blue clique on t vertices is
assumed to be at most c t². If the first core exceeds this
test, the maximum red degree F satisfies a lower bound.
Choosing β² = 32cmN balances packing a second core on
partners against greedy embedding among neighbours.
-/

noncomputable section
namespace Bounds568.Five
open Finset SimpleGraph Real Bounds567
open Bounds567.Packing Bounds567.Packing.Rare
open scoped Classical

variable {N c m F D t d : ℕ} {β X p M f : ℝ}

def threshold (c m N : ℕ) := √(32*(c:ℝ)*m*N)

lemma threshold_square (c m N : ℕ) :
    threshold c m N ^ 2 = 32*(c:ℝ)*m*N := sq_sqrt (by positivity)

lemma threshold_pos (cp : 0 < c) (mp : 0 < m) (np : 0 < N) : 0 < threshold c m N :=
  sqrt_pos_of_pos (by positivity)

lemma order_bound (cp : 0 < c) (mp : 0 < m)
    (scale : 2^80*c^4*m^9 ≤ N^8) : 1024*m ≤ N := by
  apply root_order (by decide : 0 < 8)
  apply le_trans _ scale
  calc
    _ = 2^80*1*m^8 := by rw [mul_pow]; norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ cp))
      (Nat.pow_le_pow_right mp (by decide))

lemma sixth_power (cp : 0 < c) (mp : 0 < m)
    (scale : 2^80*c^4*m^9 ≤ N^8) (big : N^3 ≤ 2^15*c*m^2*F^2) :
    2^27*c*m^3*N ≤ F^6 := by
  apply le_of_mul_le_mul_left _ (show 0 < (2^15*c*m^2)^3 by positivity)
  have z := Nat.pow_le_pow_left big 3
  have w : 2^72*c^4*m^9 ≤ N^8 := le_trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 72 ≤ 80)))) scale
  linarith only [Nat.mul_le_mul_right N w,z]

lemma partner_price (cp : 0 < c) (mp : 0 < m) (np : 0 < N)
    (scale : 2^80*c^4*m^9 ≤ N^8) (big : N^3 ≤ 2^15*c*m^2*F^2)
    (key : β = threshold c m N) :
    2048*(m:ℝ)*β ≤ (F:ℝ)^3 ∧ 65536*(c:ℝ)*m^2*N ≤ β*(F:ℝ)^3 := by
  subst β
  have p := threshold_pos cp mp np
  have a : (2:ℝ)^27*c*m^3*N ≤ (F:ℝ)^6 := by
    exact_mod_cast sixth_power cp mp scale big
  have b : 2048*(m:ℝ)*threshold c m N ≤ (F:ℝ)^3 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    linarith only [a,congrArg (fun z => (m:ℝ)^2*z) (threshold_square c m N)]
  exact ⟨b,by
    linarith only [mul_le_mul_of_nonneg_right b p.le,
      congrArg (fun z => (m:ℝ)*z) (threshold_square c m N)]⟩

#print axioms order_bound
#print axioms sixth_power
#print axioms partner_price
end Bounds568.Five
