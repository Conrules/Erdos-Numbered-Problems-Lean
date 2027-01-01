import ErdosGraph3.StarCopiesRadius

/-!
# An explicit exponent for the whole-list test

The odd moment has size O((q+2)(R+log(4n))). The sharp
exponent multiplies this scale by a quantity linear in nL
and in log(1/b). Only a logarithmic allowance in n is used
for summing the exceptional probabilities.
-/

noncomputable section
namespace Bounds562.Star.Copies
open Finset Real Split
open scoped Classical

variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
  {μ : Law V} {σ : Law X} {τ : Law Y}
  {a b c d e H L M R q δ η : ℝ} {k m n p : ℕ}

def margin (n : ℕ) (R : ℝ) := R + log (4*n)

def order (q : ℝ) (n : ℕ) (R : ℝ) := 2*⌈(q+2)*margin n R⌉₊+1

def price (q : ℝ) (n : ℕ) (L b R : ℝ) :=
  ((order q n R:ℝ)+1)*loss n L b + margin n R

lemma margin_nonneg (v : 0 < n) (r : 0 ≤ R) : 0 ≤ margin n R := by
  have u : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from v)
  exact add_nonneg r (log_nonneg (by linarith only [u]))

lemma order_odd (q : ℝ) (n : ℕ) (R : ℝ) : Odd (order q n R) := ⟨_,rfl⟩

lemma order_size (h : 0 < q) (v : 0 < n) (r : 0 ≤ R) :
    (order q n R:ℝ) ≤ 2*(q+2)*margin n R+3 := by
  have y := margin_nonneg v r
  have k := Nat.ceil_lt_add_one (show 0 ≤ (q+2)*margin n R by positivity)
  unfold order
  push_cast
  linarith only [k]

lemma drive (h : 0 < q) (n : ℕ) (R : ℝ) :
    exp (-(order q n R:ℝ)/(q+2)) ≤ exp (-margin n R) := by
  rw [exp_le_exp,div_le_iff₀ (by positivity),neg_mul,neg_le_neg_iff,mul_comm]
  unfold order
  push_cast
  linarith only [Nat.le_ceil ((q+2)*margin n R),
    Nat.cast_nonneg (α := ℝ) ⌈(q+2)*margin n R⌉₊]

lemma tail_cap (v : 0 < b) (w : 0 ≤ L) (n : ℕ) (H : ℝ) :
    tail H b ≤ exp (loss n L b-H) := by
  rw [tail,loss,sub_right_comm,exp_sub _ (log b),exp_log v,sub_eq_add_neg,exp_add]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by
    linarith only [add_one_le_exp (2*n*L+1),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) w]) (exp_pos _).le) v.le

#print axioms order_size
#print axioms drive
#print axioms tail_cap
end Bounds562.Star.Copies
