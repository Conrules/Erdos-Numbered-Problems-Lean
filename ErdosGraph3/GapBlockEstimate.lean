import ErdosGraph3.GapOrderBound

/-!
# A finite off-diagonal bound for blocks of length d

We choose x = (k−2)/(5(d+2) log k). Whenever x ≥ 2,
the elementary weighted counting estimate applies and
gives R(d+1,k) > x^((d+2)/2).
-/

noncomputable section
namespace RamseyGaps.Blocks
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {k l m n s t d : ℕ} {x y : ℝ}

def base (d : ℕ) (t : ℝ) := (t-2)/(5*(d+2)*log t)

lemma upper_base (p : 2 ≤ x) (d : ℕ) :
    base d x ≤ x := by
  have l : 1/2 ≤ log x := by
    refine le_trans ?_ (one_sub_inv_le_log_of_pos (by linarith : 0 < x))
    rw [le_sub_comm,←one_div,div_le_iff₀ (by linarith)]
    linarith only [p]
  have a : 0 < log x := by linarith
  have u : 1 ≤ 5*((d:ℝ)+2)*log x :=
    by nlinarith [Nat.cast_nonneg (α := ℝ) d]
  unfold base
  rw [div_le_iff₀ (by positivity)]
  exact (by linarith : x-2 ≤ x).trans (le_mul_of_one_le_right (by linarith) u)

theorem estimate (q : 2 ≤ k) (p : 2 ≤ d)
    (a : 2 ≤ base d k) : (base d k)^(((d:ℝ)+2)/2) < (R (d+1) k:ℝ) := by
  have l : (2:ℝ) ≤ k := by exact_mod_cast q
  have v : 0 < log k := log_pos (by linarith)
  have b : 0 < base d k := by linarith
  have e : (↑(d+1:ℕ)+1:ℝ)*(4*base d k+1)*log (base d k) ≤ k-2 := by
    calc
      _ ≤ (↑(d+1:ℕ)+1:ℝ)*(5*base d k)*log k := by
        have h := log_nonneg (show 1 ≤ base d k by linarith)
        gcongr
        · linarith
        · exact upper_base l d
      _ = _ := by
        push_cast
        rw [show ((d:ℝ)+1+1)*(5*base d k)*log k =
          base d k*(5*(d+2)*log k) by ring,base,div_mul_cancel₀ _ (by positivity)]
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  rw [←rpow_mul_natCast b.le,Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num),
    show (d:ℝ)+2 = ↑(d+1+1:ℕ) by push_cast;ring,rpow_natCast]
  exact Orders.pair_bound (by omega) q a e
#print axioms upper_base
#print axioms estimate
end RamseyGaps.Blocks
