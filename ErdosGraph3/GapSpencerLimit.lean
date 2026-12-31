import ErdosGraph3.GapSpencerCoarse

/-!
# Erdős 1029: the Spencer constant

For every c < √2/e the normalized diagonal Ramsey number
eventually exceeds c. This is the classical local-lemma
lower bound of Spencer (1975). Whether the normalized
sequence tends to infinity remains open.
-/

noncomputable section
namespace RamseyGaps.Spencer
open Finset Filter Real
open scoped Classical

variable {k l m n N : ℕ} {x t y u a b : ℝ}

lemma negligible (p : 0 < a) :
    ∀ᶠ k : ℕ in atTop, correction k ≤ a*k := by
  obtain ⟨n,h⟩ := exists_nat_gt ((3/2 * log (3/a) + 3) / (a/2))
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_ge_atTop n] with k i j
  have u : 0 < (k:ℝ) := by exact_mod_cast i
  have l := affine u (by positivity : 0 < 3/a)
  rw [div_div_eq_mul_div] at l
  have v := (div_lt_iff₀ (half_pos p)).mp
    (h.trans_le (Nat.cast_le.mpr j : (n:ℝ) ≤ k))
  linarith only [v,l]

/-- The conventional asymptotic form of Spencer's result. -/
theorem lower (h : a < √2 / exp 1) :
    ∀ᶠ k : ℕ in atTop, a < (diag k:ℝ) / ((k:ℝ) * 2^((k:ℝ)/2)) := by
  let c := √2 / exp 1
  have p : 0 < c := by unfold c;positivity
  have t : 0 < (c-a)/c := div_pos (sub_pos.mpr h) p
  filter_upwards [eventually_ge_atTop (6:ℕ),negligible t] with k i j
  have u : 0 < (k:ℝ) := by exact_mod_cast show 0 < k by omega
  have l := mul_le_mul_of_nonneg_left j p.le
  rw [←mul_assoc,mul_div_cancel₀ _ p.ne'] at l
  have w := finite_bound (by omega : 3 ≤ k)
    (correction_ge (show (6:ℝ) ≤ k by exact_mod_cast i)) le_rfl
  rw [lt_div_iff₀ (by positivity)]
  change 2 + c * 2^((k:ℝ)/2) * (k-correction k) < (diag k:ℝ) at w
  linarith only [w,mul_le_mul_of_nonneg_right l (by positivity :
    0 ≤ (2:ℝ)^((k:ℝ)/2))]
#print axioms negligible
#print axioms lower
end RamseyGaps.Spencer
