import ErdosGraph3.SkewEntropyAtom

/-!
# Entropy estimate for one selection

The linear term in the logarithmic cost is log 2 minus
the binary entropy, with at most a logarithmic loss.
-/

noncomputable section
namespace Bounds563.Entropy
open Finset Real Filter Bounds563 Bounds563.Select
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {X Y S T U P Q A B : Finset V} {x y : V}
  {a b k j m n r s t w : ℕ} {α β c d p q u v z : ℝ}

lemma price_pos (f : w ≤ t) : 0 < price t w := zero_lt_one.trans_le (price_one f)

lemma log_choose (t : ℕ) (h : 0 < p) (q : p ≤ 1/2) :
    (t:ℝ)*binEntropy p + log p - log (t+1:ℝ) ≤
      log (t.choose (mode t p):ℝ) := by
  have a : p < 1 := by linarith
  have b : 0 < 1-p := by linarith
  have m := mode_le t h a
  have z : 0 < (t.choose (mode t p):ℝ) := Nat.cast_pos.mpr (Nat.choose_pos m)
  have u := log_nonneg (atom t h a)
  unfold weight at u
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) z.ne'] at u
  linarith only [u,term_cost h q m (high t p)]

lemma rate_nn (p : ℝ) : 0 ≤ rate p := sub_nonneg.mpr binEntropy_le_log_two

lemma rate_pos (q : p < 1/2) : 0 < rate p :=
  sub_pos.mpr (binEntropy_lt_log_two.mpr (by linarith))

theorem log_price (t : ℕ) (h : 0 < p) (q : p ≤ 1/2) :
    log (price t (mode t p)) ≤ (t:ℝ)*rate p + log (t+1:ℝ) + (log 4-log p) := by
  have m := mode_le t h (by linarith)
  have z : 0 < (t.choose (mode t p):ℝ) := Nat.cast_pos.mpr (Nat.choose_pos m)
  rw [price,log_div (by positivity) z.ne',log_mul (by positivity) (by positivity),log_pow,rate]
  linarith only [log_choose t h q]
#print axioms log_choose
#print axioms rate_nn
#print axioms rate_pos
#print axioms log_price
end Bounds563.Entropy
