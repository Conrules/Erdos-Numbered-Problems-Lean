import ErdosGraph3.OddRaceSample

/-!
# Integer cutoffs from eleven denominator ranges

For each a one can take the cost multiplied by (5/2)·32400/32399.
Round the resulting leading coefficient upwards in units of
1/1000. The lower envelope can be evaluated on natural numbers.
-/

namespace Bounds609.Race
open Sharp (loss)

def Fits (k b : ℕ) : Prop :=
  ∃ (a : ℕ) (d : ℝ), 8 ≤ d ∧ 5/2*32400/32399 * rate a ≤ d ∧
    0.6932 * (d*k) * ((k:ℝ)+a+6) ≤ (b:ℝ)/1000

variable {k b c : ℕ}

theorem Fits.min (h : Fits k b) (h' : Fits k c) : Fits k (Min.min b c) := by
  rcases le_total b c with e|e
  · rwa [min_eq_left e]
  · rwa [min_eq_right e]

theorem fits_of_cost (k a C : ℕ)
    (h : 0.6932 * (5/2*32400/32399 * rate a) ≤ (C:ℝ)/1000) :
    Fits k (C*k*(k+(a+6))) := by
  refine ⟨a,5/2*32400/32399 * rate a,?_,le_rfl,?_⟩
  · unfold rate
    have h0 : 0 ≤ loss a := by unfold loss; positivity
    linarith only [h0]
  · push_cast
    linarith only [mul_le_mul_of_nonneg_right h
      (show 0 ≤ (k:ℝ)*((k:ℝ)+a+6) by positivity)]

def weight (k : ℕ) : ℕ :=
  min (6282*k*(k+9))
    (min (6029*k*(k+10))
    (min (5903*k*(k+11))
    (min (5839*k*(k+12))
    (min (5808*k*(k+13))
    (min (5792*k*(k+14))
    (min (5784*k*(k+15))
    (min (5780*k*(k+16))
    (min (5778*k*(k+17))
    (min (5777*k*(k+18))
    (5776*k*(k+20)))))))))))

def cutoff (k : ℕ) : ℕ := (weight k + 999)/1000

set_option maxHeartbeats 800000 in
theorem fits_weight (k : ℕ) : Fits k (weight k) := by
  unfold weight
  refine Fits.min (fits_of_cost k 3 6282 (by norm_num [rate,loss])) ?_
  refine Fits.min (fits_of_cost k 4 6029 (by norm_num [rate,loss])) ?_
  refine Fits.min (fits_of_cost k 5 5903 (by norm_num [rate,loss])) ?_
  refine Fits.min (fits_of_cost k 6 5839 (by norm_num [rate,loss])) ?_
  refine Fits.min (fits_of_cost k 7 5808 (by norm_num [rate,loss])) ?_
  refine Fits.min (fits_of_cost k 8 5792 (by norm_num [rate,loss])) ?_
  refine Fits.min (fits_of_cost k 9 5784 (by norm_num [rate,loss])) ?_
  refine Fits.min (fits_of_cost k 10 5780 (by norm_num [rate,loss])) ?_
  refine Fits.min (fits_of_cost k 11 5778 (by norm_num [rate,loss])) ?_
  refine Fits.min (fits_of_cost k 12 5777 (by norm_num [rate,loss])) ?_
  exact fits_of_cost k 14 5776 (by norm_num [rate,loss])

theorem weight_3 (k : ℕ) : weight k ≤ 6282*k*(k+9) := min_le_left _ _

theorem weight_8 (k : ℕ) : weight k ≤ 5792*k*(k+14) := by
  unfold weight
  iterate 5 apply min_le_of_right_le
  exact min_le_left _ _

theorem weight_14 (k : ℕ) : weight k ≤ 5776*k*(k+20) := by
  unfold weight
  iterate 10 apply min_le_of_right_le
  exact le_rfl

theorem fits_cutoff (k : ℕ) :
    ∃ (a : ℕ) (d : ℝ), 8 ≤ d ∧ 5/2*32400/32399 * rate a ≤ d ∧
      0.6932 * (d*k) * ((k:ℝ)+a+6) ≤ cutoff k := by
  obtain ⟨a,d,hd,hc,ht⟩ := fits_weight k
  refine ⟨a,d,hd,hc,ht.trans ?_⟩
  rw [div_le_iff₀ (by norm_num)]
  exact_mod_cast (show weight k ≤ cutoff k * 1000 by unfold cutoff; omega)

#print axioms fits_cutoff
end Bounds609.Race
