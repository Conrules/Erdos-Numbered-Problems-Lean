import ErdosGraph3.SchutteBranch

/-!
# Rational inputs for the path bounds
-/

noncomputable section
namespace Bounds902.Sample
open Real LogCert

theorem endpoint_cert {a b : ℝ} (m n i j u v : ℕ) (pos : 0 < n) (lt : n < m)
    (h : Above (2^i*n) m u 100000000000 17)
    (k : Above (2^j*(m-n)) m v 100000000000 17)
    (e : a*((m:ℝ)/n)+b ≤ (i:ℝ)*0.69314718055994 - (u:ℝ)/100000000000 +
      ((m:ℝ)/n-1)*((j:ℝ)*0.69314718055994 - (v:ℝ)/100000000000)) :
    Endpoint a b ((m:ℝ)/n) := by
  have pn : (0:ℝ) < n := by positivity
  have l : (n:ℝ) < m := by exact_mod_cast lt
  refine endpoint ((one_lt_div pn).mpr l) ?_ ?_ e
  · simpa only [Nat.cast_ofNat] using log_lower h
  · rw [show (m:ℝ)/n / ((m:ℝ)/n-1) = (m:ℝ)/(m-n:ℝ) by
          rw [div_sub_one pn.ne',div_div_div_cancel_right₀ pn.ne']]
    simpa only [Nat.cast_ofNat,Nat.cast_sub lt.le] using log_lower k

theorem Charge.first {s x : ℝ} (h : Charge s x) : Charge (1*s) x := by simpa

theorem Charge.pad {i : ℕ} {s x : ℝ} (h : Charge s x) :
    Charge ((Nat.rec (motive := fun _ => ℝ) 1 (fun _ a => a*1) i) * s) x := by
  have e : Nat.rec (motive := fun _ => ℝ) 1 (fun _ a => a*1) i = 1 := by
    induction i with
    | zero => rfl
    | succ i ih => exact (mul_one _).trans ih
  rw [e,one_mul]
  exact h

end Bounds902.Sample
