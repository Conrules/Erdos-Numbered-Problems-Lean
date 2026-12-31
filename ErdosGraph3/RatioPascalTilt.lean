import ErdosGraph3.RatioPascalCentral
import ErdosGraph3.GapSpencerCoarse

/-!
# A binomial estimate for unbalanced pairs

Use the binomial theorem at the weight (t/k)² and retain just the
term indexed by the larger clique bound s.
-/

noncomputable section
namespace Bounds627.Pascal
open Finset SimpleGraph Real Filter RamseyGaps Bounds627
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T X Y : Finset V}
  {k m n r s t a b d c i j l : ℕ} {x y z u v w ε : ℝ}

lemma term (s t : ℕ) (l : 0 ≤ x) (r : 0 ≤ y) :
    x^s * y^t * ((s+t).choose s:ℝ) ≤ (x+y)^(s+t) := by
  rw [add_pow]
  have q : s ∈ range (s+t+1) := mem_range.mpr (by omega)
  simpa only [Nat.add_sub_cancel_left] using
    (single_le_sum (f := fun j => x^j * y^(s+t-j) * ((s+t).choose j:ℝ))
      (fun _ _ => by positivity) q)

theorem binomial (s t : ℕ) (l : 0 < x) (r : 0 < y) :
    log ((s+t).choose s:ℝ) ≤ ((s:ℝ)+t)*log (x+y) - s*log x - t*log y := by
  have a : 0 < (s+t).choose s := Nat.choose_pos (by omega)
  have v := log_le_log (by positivity) (term s t l.le r.le)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,Nat.cast_add] at v
  linarith only [v]

lemma tilted (s : ℕ) (j : 0 < t) (p : 0 < k) :
    log ((s+t).choose s:ℝ) ≤
      ((s:ℝ)+t)*((t:ℝ)/k)^2 + 2*t*log ((k:ℝ)/t) := by
  have x := binomial s t (by norm_num : (0:ℝ) < 1)
    (by positivity : 0 < ((t:ℝ)/k)^2)
  rw [log_one,log_pow,Nat.cast_ofNat,log_div (by positivity) (by positivity)] at x
  rw [log_div (by positivity) (by positivity)]
  have w := log_le_sub_one_of_pos (by positivity : 0 < 1+((t:ℝ)/k)^2)
  linarith only [x,mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ (s:ℝ)+t)]
#print axioms term
#print axioms binomial
#print axioms tilted
end Bounds627.Pascal
