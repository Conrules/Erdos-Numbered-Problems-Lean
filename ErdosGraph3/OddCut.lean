import ErdosGraph3.OddSharpSample

/-!
# Integer cutoffs from eleven denominator ranges

For each a one can take the cost multiplied by 3·57600/57599.
Round the resulting leading coefficient upwards in units of
1/1000. The lower envelope can be evaluated on natural numbers.
-/

namespace Bounds609.Sharp

def Fits (k b : ℕ) : Prop :=
  ∃ (a : ℕ) (d : ℝ), 10 ≤ d ∧ 3*57600/57599 * cost a ≤ d ∧
    0.6932 * (d*k) * ((k:ℝ)+a+6) ≤ (b:ℝ)/1000

variable {k b c : ℕ}

theorem Fits.min (h : Fits k b) (h' : Fits k c) : Fits k (Min.min b c) := by
  rcases le_total b c with e|e
  · rwa [min_eq_left e]
  · rwa [min_eq_right e]

theorem fits_of_cost (k a C : ℕ)
    (h : 0.6932 * (3*57600/57599 * cost a) ≤ (C:ℝ)/1000) :
    Fits k (C*k*(k+(a+6))) := by
  refine ⟨a,3*57600/57599 * cost a,?_,le_rfl,?_⟩
  · unfold cost
    have h0 : 0 ≤ loss a := by unfold loss; positivity
    linarith only [h0]
  · push_cast
    linarith only [mul_le_mul_of_nonneg_right h
      (show 0 ≤ (k:ℝ)*((k:ℝ)+a+6) by positivity)]

def weight (k : ℕ) : ℕ :=
  min (7842*k*(k+9))
    (min (7538*k*(k+10))
    (min (7386*k*(k+11))
    (min (7310*k*(k+12))
    (min (7272*k*(k+13))
    (min (7253*k*(k+14))
    (min (7244*k*(k+15))
    (min (7239*k*(k+16))
    (min (7237*k*(k+17))
    (min (7235*k*(k+18))
    (7234*k*(k+20)))))))))))

def cutoff (k : ℕ) : ℕ := (weight k + 999)/1000

set_option maxHeartbeats 800000 in
theorem fits_weight (k : ℕ) : Fits k (weight k) := by
  unfold weight
  refine Fits.min (fits_of_cost k 3 7842 (by norm_num [cost,loss])) ?_
  refine Fits.min (fits_of_cost k 4 7538 (by norm_num [cost,loss])) ?_
  refine Fits.min (fits_of_cost k 5 7386 (by norm_num [cost,loss])) ?_
  refine Fits.min (fits_of_cost k 6 7310 (by norm_num [cost,loss])) ?_
  refine Fits.min (fits_of_cost k 7 7272 (by norm_num [cost,loss])) ?_
  refine Fits.min (fits_of_cost k 8 7253 (by norm_num [cost,loss])) ?_
  refine Fits.min (fits_of_cost k 9 7244 (by norm_num [cost,loss])) ?_
  refine Fits.min (fits_of_cost k 10 7239 (by norm_num [cost,loss])) ?_
  refine Fits.min (fits_of_cost k 11 7237 (by norm_num [cost,loss])) ?_
  refine Fits.min (fits_of_cost k 12 7235 (by norm_num [cost,loss])) ?_
  exact fits_of_cost k 14 7234 (by norm_num [cost,loss])

theorem weight_3 (k : ℕ) : weight k ≤ 7842*k*(k+9) := min_le_left _ _

theorem weight_9 (k : ℕ) : weight k ≤ 7244*k*(k+15) := by
  unfold weight
  iterate 6 apply min_le_of_right_le
  exact min_le_left _ _

theorem weight_14 (k : ℕ) : weight k ≤ 7234*k*(k+20) := by
  unfold weight
  iterate 10 apply min_le_of_right_le
  exact le_rfl

theorem fits_cutoff (k : ℕ) :
    ∃ (a : ℕ) (d : ℝ), 10 ≤ d ∧ 3*57600/57599 * cost a ≤ d ∧
      0.6932 * (d*k) * ((k:ℝ)+a+6) ≤ cutoff k := by
  obtain ⟨a,d,hd,hc,ht⟩ := fits_weight k
  refine ⟨a,d,hd,hc,ht.trans ?_⟩
  rw [div_le_iff₀ (by norm_num)]
  exact_mod_cast (show weight k ≤ cutoff k * 1000 by unfold cutoff; omega)

#print axioms fits_cutoff
end Bounds609.Sharp
