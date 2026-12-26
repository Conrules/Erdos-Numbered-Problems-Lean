import ErdosGraph3.SchutteLog
import ErdosGraph3.SchutteMode

/-!
# Affine lower bounds on the logarithm of a binomial coefficient

The optimizer of the Bernoulli cross entropy is explicit. At the two
endpoints of an interval this gives bounds for *all* Bernoulli parameters.
Interpolate, then choose the parameter n/m and use the binomial mode.
-/

noncomputable section
namespace Bounds902.Sample
open Real
variable {m n : ℕ}

def ent (x : ℝ) : ℝ := log x + (x-1) * log (x/(x-1))
def cost (x q : ℝ) : ℝ := -log q - (x-1) * log (1-q)

theorem ent_min {x q : ℝ} (hx : 1 < x) (hq : 0 < q) (hq' : q < 1) :
    ent x ≤ cost x q := by
  have hx0 : 0 < x := by linarith
  have hy : 0 < x-1 := by linarith
  have hr : 0 < 1-q := by linarith
  have h := log_le_sub_one_of_pos (mul_pos hq hx0)
  have k := log_le_sub_one_of_pos (mul_pos hr (div_pos hx0 hy))
  rw [log_mul hq.ne' hx0.ne'] at h
  rw [log_mul hr.ne' (div_pos hx0 hy).ne'] at k
  have j := mul_le_mul_of_nonneg_left k hy.le
  rw [mul_sub, ← mul_assoc, mul_comm (x-1) (1-q), mul_assoc,
      mul_div_cancel₀ _ hy.ne'] at j
  unfold ent cost
  linarith only [h,j]

def Endpoint (a b x : ℝ) : Prop := 1 < x ∧ a*x+b ≤ ent x

theorem endpoint {a b x c d : ℝ} (hx : 1 < x) (h : c ≤ log x)
    (k : d ≤ log (x/(x-1))) (e : a*x+b ≤ c + (x-1)*d) : Endpoint a b x :=
  ⟨hx,e.trans (add_le_add h (mul_le_mul_of_nonneg_left k (sub_nonneg.mpr hx.le)))⟩

theorem interpolate {a b l t x q : ℝ} (hl : Endpoint a b l) (ht : Endpoint a b t)
    (lo : l ≤ x) (hi : x ≤ t) (hq : 0 < q) (hq' : q < 1) :
    a*x+b ≤ cost x q := by
  have L := hl.2.trans (ent_min hl.1 hq hq')
  have H := ht.2.trans (ent_min ht.1 hq hq')
  unfold cost at *
  rcases le_total (a+log (1-q)) 0 with h | h
  · linarith only [L, mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr lo)]
  · linarith only [H, mul_nonneg h (sub_nonneg.mpr hi)]

theorem log_choose (hn : 0 < n) (hm : n < m) :
    (n:ℝ) * cost ((m:ℝ)/n) ((n:ℝ)/m) - log (m+1 : ℝ) ≤ log (m.choose n : ℝ) := by
  have pn : 0 < (n:ℝ) := by positivity
  have lt : (n:ℝ) < m := by exact_mod_cast hm
  have pm := pn.trans lt
  have pd := sub_pos.mpr lt
  have pc : 0 < (m.choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm.le)
  have bound : (m:ℝ)^m ≤ ((m:ℝ)+1)*((n:ℝ)^n*((m:ℝ)-n)^(m-n)*(m.choose n : ℝ)) := by
    have b := (Nat.cast_le (α := ℝ)).mpr (modal_mass hm)
    push_cast [Nat.cast_sub hm.le] at b
    exact b
  have b := Real.log_le_log (by positivity) bound
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) pc.ne',
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,
    Nat.cast_sub hm.le] at b
  unfold cost
  rw [show 1-(n:ℝ)/m = ((m:ℝ)-n)/m by field_simp,
      log_div pn.ne' pm.ne',log_div pd.ne' pm.ne',mul_sub,← mul_assoc,
      mul_sub (n:ℝ),mul_div_cancel₀ _ pn.ne']
  linarith only [b]

/-- The rounding costs for all levels used here, including the union bound. -/
theorem overhead {x : ℝ} (hn : 1000000000000 ≤ n)
    (pos : 0 < x) (small : x ≤ 1000*(n:ℝ)) :
    log x ≤ 0.00000000005 * (n:ℝ) := by
  have big : (1000000000000 : ℝ) ≤ n := by exact_mod_cast hn
  have e := log_le_sub_one_of_pos (div_pos pos (by positivity : (0:ℝ) < 2^60))
  rw [log_div pos.ne' (by positivity),log_pow] at e
  norm_num at e
  linarith only [big, small, e, Real.log_two_lt_d9]

theorem log_scale {x : ℝ} (hn : 1000000000000 ≤ n)
    (pos : 0 < x) (small : x ≤ 1000*(n:ℝ)*2^n) :
    log x ≤ 0.6931471809 * (n:ℝ) := by
  have pn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h := log_le_log pos small
  rw [log_mul (by positivity) (by positivity),log_pow] at h
  linarith only [h, overhead hn (mul_pos (by norm_num) pn) (le_refl _),
    mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le pn.le]

theorem chord {a b l t : ℝ} (hl : Endpoint a b l) (ht : Endpoint a b t)
    (ht' : t ≤ 999) (hn : 1000000000000 ≤ n)
    (lo : l*(n:ℝ) ≤ m) (hi : (m:ℝ) ≤ t*n) :
    a*(m:ℝ) + (b-0.00000000005)*n ≤ log (m.choose n : ℝ) := by
  have pos : 0 < n := by omega
  have pn : 0 < (n:ℝ) := by positivity
  have lt : (n:ℝ) < m := by
    linarith only [lo,mul_lt_mul_of_pos_right hl.1 pn]
  have pm := pn.trans lt
  have r := interpolate hl ht ((le_div_iff₀ pn).mpr lo) ((div_le_iff₀ pn).mpr hi)
    (div_pos pn pm) ((div_lt_one pm).mpr lt)
  have w := mul_le_mul_of_nonneg_left r pn.le
  rw [mul_add,← mul_assoc,mul_comm (n:ℝ) a,mul_assoc,mul_div_cancel₀ _ pn.ne'] at w
  have big : (1000000000000:ℝ) ≤ n := by exact_mod_cast hn
  have e := overhead (x := (m:ℝ)+1) hn (by positivity)
    (by linarith only [hi, big, mul_le_mul_of_nonneg_right ht' pn.le])
  linarith only [w, e, log_choose pos (Nat.cast_lt.mp lt)]

end Bounds902.Sample
