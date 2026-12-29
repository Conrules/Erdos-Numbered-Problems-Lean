import ErdosGraph3.SparseRankBuckets

/-!
# Scaling the configuration costs

Write n=x^a. At the threshold the expected weighted number of
occurrences has scale n^r/x^b, up to the sampling multiplier.
A strict overload gains at least an entire factor x, because
the comparison of exponents is over the integers.
-/

noncomputable section
namespace Bounds766.Rank
open Finset Bounds766.Occupancy
open scoped Classical

variable {a b r k n m s t : ℕ} {δ L p c x : ℝ}

def unitSize (r b n : ℕ) (x : ℝ) := (n:ℝ)^r / x^b

lemma unit_pos (h : 0 < n) (hx : 0 < x) (r b : ℕ) : 0 < unitSize r b n x := by
  unfold unitSize
  positivity

lemma tight_scale (hx : 1 ≤ x) (e : x^a = n)
    (h : b*m+a*r = a*s+b) (p : ℝ) :
    (n:ℝ)^s*p^m = unitSize r b n x * (p*x^b)^m := by
  have z : 0 < x := by linarith
  rw [unitSize,div_mul_eq_mul_div,eq_div_iff (by positivity)]
  calc
    _ = x^(a*s+b)*p^m := by rw [← e,pow_add,pow_mul]; ring
    _ = _ := by rw [← h,pow_add,pow_mul,pow_mul,← e,mul_pow]; ring

lemma over_scale (hx : 1 ≤ x) (e : x^a = n) (h : a*s+b < b*m+a*r)
    (p₀ : 0 ≤ p) (room : (p*x^b)^m ≤ x) :
    (n:ℝ)^s*p^m ≤ unitSize r b n x := by
  have z : 0 < x := by linarith
  rw [unitSize,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ z).mp
  calc
    _ = x^(a*s+b+1)*p^m := by rw [← e,pow_succ,pow_add,pow_mul]; ring
    _ ≤ x^(b*m+a*r)*p^m := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hx h) (by positivity)
    _ = (n:ℝ)^r*(p*x^b)^m := by rw [pow_add,pow_mul,pow_mul,← e,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left room (by positivity)

lemma events_small (hx : 1 ≤ x) (e : x^a = n)
    (h : a*s+b < b*m+a*r) (p₀ : 0 ≤ p) (j : 1 ≤ p*x^b)
    (room : (p*x^b)^t ≤ x) (w : m ≤ t) :
    (n:ℝ)^s * (p^m*m) ≤ (t:ℝ)*unitSize r b n x := by
  rw [← mul_assoc,mul_comm (t:ℝ)]
  exact mul_le_mul (over_scale hx e h p₀ ((pow_le_pow_right₀ j w).trans room))
    (by exact_mod_cast w) (by positivity) (by
      have : 0 ≤ x := by linarith
      unfold unitSize
      positivity)

theorem ambient_lower (h : 2*r ≤ n) : (n:ℝ)^r ≤ (base r:ℝ)*n.choose r := by
  have v : (n:ℝ) ≤ 2*((n+1-r:ℕ):ℝ) := by exact_mod_cast (show n ≤ 2*(n+1-r) by omega)
  have f := Nat.pow_le_choose (α := ℝ) r n
  rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos r)] at f
  exact (pow_le_pow_left₀ (by positivity) v r).trans (by
    rw [mul_pow,base,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left f (by positivity)).trans_eq (by ring))

#print axioms tight_scale
#print axioms over_scale
#print axioms events_small
#print axioms ambient_lower
end Bounds766.Rank
