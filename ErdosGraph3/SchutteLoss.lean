import ErdosGraph3.SchutteWindow
import ErdosGraph3.SchutteRead
import Mathlib.Data.Nat.Sqrt

/-!
# Keeping track of the logarithmic terms

A triangular window with integral radius just above the square root gives
a factor at most 3 sqrt(n). At n ≥ 100000 this costs at most 0.6 log n,
independent of the size of the pool. The comparison cost is at most
n log 2 + 1.3 log n for up to 31 tests.
-/

noncomputable section
namespace Bounds902.Sample
open Real Finset
variable {n m : ℕ}

theorem window_scale (hn : 0 < n) :
    let r := n.sqrt+1
    (2*n+r^2)^2 ≤ 3^2*n*r^2 := by
  let r := n.sqrt+1
  have low : n ≤ r^2 := (Nat.sqrt_lt'.mp (Nat.lt_succ_self n.sqrt)).le
  have high : r^2 ≤ 4*n := by
    unfold r
    rw [show (n.sqrt+1)^2 = n.sqrt^2+2*n.sqrt+1 by ring]
    have := Nat.sqrt_le' n
    have := Nat.sqrt_le_self n
    omega
  have aux := Nat.mul_le_mul_left (r^2-n) high
  have eq := Nat.sub_add_cancel low
  change (2*n+r^2)^2 ≤ 3^2*n*r^2
  nlinarith

theorem log_window (hn : 100000 ≤ n) :
    let r := n.sqrt+1
    log ((2:ℝ)*n+(r:ℝ)^2) - log r ≤ 0.6*log n := by
  let r := n.sqrt+1
  have pn : 0 < n := by omega
  have pr : 0 < r := Nat.succ_pos _
  have e : ((2:ℝ)*n+(r:ℝ)^2)^2 ≤ (3:ℝ)^2*n*(r:ℝ)^2 := by
    exact_mod_cast (show (2*n+r^2)^2 ≤ 3^2*n*r^2 from window_scale pn)
  have h := log_le_log (by positivity) e
  rw [log_pow,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow] at h
  have l := log_le_log (by positivity) (show (3:ℝ)^10 ≤ n by
    exact_mod_cast (show 3^10 ≤ n by omega))
  rw [log_pow] at l
  push_cast at l h
  change log ((2:ℝ)*n+(r:ℝ)^2) - log r ≤ _
  linarith only [h,l]

theorem log_choose_sharp (hn : 100000 ≤ n) (lt : n < m) :
    (n:ℝ) * cost ((m:ℝ)/n) ((n:ℝ)/m) - 0.6*log n ≤ log (m.choose n : ℝ) := by
  let r := n.sqrt+1
  have pr : 0 < r := Nat.succ_pos _
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have dm : (n:ℝ) < m := by exact_mod_cast lt
  have pm := pn.trans dm
  have pd := sub_pos.mpr dm
  have pc : 0 < (m.choose n : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos lt.le)
  have bound := (Nat.cast_le (α := ℝ)).mpr (modal_window lt r)
  push_cast [Nat.cast_sub lt.le] at bound
  have b := Real.log_le_log (by positivity) bound
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) pc.ne',log_mul (by positivity) (by positivity),
    log_pow (m:ℕ),log_pow (n:ℕ),log_pow ((m:ℝ)-n),Nat.cast_sub lt.le] at b
  unfold cost
  rw [show 1-(n:ℝ)/m = ((m:ℝ)-n)/m by field_simp,
      log_div pn.ne' pm.ne',log_div pd.ne' pm.ne',mul_sub,← mul_assoc,
      mul_sub (n:ℝ),mul_div_cancel₀ _ pn.ne']
  have w := log_window hn
  linarith only [b,w]

theorem sharp_points {V : Type*} {R : Finset V} {a b l t : ℝ}
    (hl : Endpoint a b l) (ht : Endpoint a b t) (hn : 100000 ≤ n)
    (lo : l*n ≤ (R.card:ℝ)) (hi : (R.card:ℝ) ≤ t*n) :
    a*(R.card:ℝ) + b*n - 0.6*log n ≤ log (size n R) := by
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have lt : (n:ℝ) < R.card := by
    linarith only [lo,mul_lt_mul_of_pos_right hl.1 pn]
  have pm := pn.trans lt
  have e := interpolate hl ht ((le_div_iff₀ pn).mpr lo) ((div_le_iff₀ pn).mpr hi)
    (div_pos pn pm) ((div_lt_one pm).mpr lt)
  have w := mul_le_mul_of_nonneg_left e pn.le
  rw [mul_add,← mul_assoc,mul_comm (n:ℝ) a,mul_assoc,mul_div_cancel₀ _ pn.ne'] at w
  unfold size
  linarith only [w, log_choose_sharp hn (Nat.cast_lt.mp lt)]

theorem log_scale_sharp {x : ℝ} (hn : 100000 ≤ n)
    (pos : 0 < x) (small : x ≤ 31*(n:ℝ)*2^n) :
    log x ≤ 0.6931471808 * (n:ℝ) + 1.3 * log n := by
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have l := log_le_log (by positivity) (show (31:ℝ)^10 ≤ (n:ℝ)^3 by
    exact_mod_cast ((show 31^10 ≤ 100000^3 by decide).trans (Nat.pow_le_pow_left hn 3)))
  rw [log_pow,log_pow] at l
  push_cast at l
  have h := log_le_log pos small
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow] at h
  linarith only [h,l,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le pn.le]

theorem Selector.finite_constraints {V : Type*} [Fintype V] [DecidableEq V]
    {G : V → V → Prop} {k : ℕ} {R : Finset V} (F : Selector G n)
    (T : Good G n) (hn : 100000 ≤ n)
    (cap : Fintype.card V ≤ n*2^n) (pool : Pool G n (k+1) R)
    (cs : List (Comparison V)) (valid : ∀ C ∈ cs, C.delay < k)
    (short : cs.length ≤ 31) :
    ∃ us, F.Paths k R us ∧ ∀ C ∈ cs, ∀ {z : ℝ},
      Charge (F.score R us C) z → z ≤ 0.6931471808 * n + 1.3 * log n := by
  obtain ⟨us,h,hc⟩ := F.simultaneous (pool.ready T k (Nat.le_succ _)) cs valid
  refine ⟨us,h,?_⟩
  intro C hm z hz
  have bd : (cs.length:ℝ)*Fintype.card V ≤ 31*(n:ℝ)*2^n := by
    rw [mul_assoc]
    exact_mod_cast Nat.mul_le_mul short cap
  exact hz.2.trans (log_scale_sharp hn hz.1 ((hc C hm).trans bd))

#print axioms log_choose_sharp
end Bounds902.Sample
