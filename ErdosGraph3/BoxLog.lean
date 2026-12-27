import ErdosGraph3.BoxGridLift
import ErdosGraph3.BoxFamily
import Mathlib.Data.Nat.Log

/-!
# Erdős 609: an explicit logarithmic saving in dimension

Set R(n) = Z n 1 and y = floor(log₂ n). For n ≥ 2,
k = floor(1620 R(n)/y) colours suffice to keep all monochromatic
odd cycles of the complete graph on 2^k+1 vertices of length at
least 2n+1. For y > 340 the numerator constant may be reduced
to 1280 by replacing the denominator by y−340.

This compares constructions and leaves the growth of f open.
The constants are made explicit to avoid asymptotic bookkeeping.
-/

namespace Bounds609.Box
variable {n k L : ℕ}

theorem ordinary_dimension (hn : 0 < n) : dimension n ≤ Z n 1 :=
  dimension_le (ordinary hn (by decide))

theorem logarithmic (hn : 0 < n) :
    (Nat.log 2 n-340)*dimension n ≤ 1280*Z n 1 := by
  let y := Nat.log 2 n
  by_cases hs : y ≤ 1620
  · exact Nat.mul_le_mul (show y-340 ≤ 1280 by omega) (ordinary_dimension hn)
  let L := (y-21)/320
  have hl : 5 ≤ L := by unfold L; omega
  have hp : 2^(320*L+21) ≤ n := by
    apply le_trans _ (Nat.pow_log_le_self 2 hn.ne')
    apply Nat.pow_le_pow_right (by decide)
    change 320*L+21 ≤ y
    unfold L
    omega
  obtain ⟨d,hd,he⟩ := grid_root hl hp
  have ht : y-340 ≤ 320*L := by unfold L; omega
  refine le_trans (Nat.mul_le_mul ht (dimension_le hd)) ?_
  linarith only [he]

theorem logarithmic_all (hn : 0 < n) :
    Nat.log 2 n*dimension n ≤ 1620*Z n 1 := by
  have he := logarithmic hn
  have hl := Nat.mul_le_mul_right (dimension n)
    (show Nat.log 2 n ≤ Nat.log 2 n-340 + 340 by omega)
  linarith only [ordinary_dimension hn,he,hl]

theorem log_bound (hn : 2 ≤ n) (hk : 1620*Z n 1 / Nat.log 2 n ≤ k) :
    2*n+1 ≤ f k := by
  have he := logarithmic_all (by omega : 0 < n)
  rw [mul_comm] at he
  have hl := (Nat.le_div_iff_mul_le (Nat.log_pos (by decide) hn)).mpr he
  exact (realized (by omega : 0 < n)).lower (by omega) (hl.trans hk)

theorem log_sharp (hn : 340 < Nat.log 2 n) :
    2*n+1 ≤ f (1280*Z n 1 / (Nat.log 2 n-340)) := by
  have hp : 0 < n := by
    by_contra! he
    rw [show n = 0 by omega] at hn
    simp at hn
  have he := logarithmic hp
  rw [mul_comm] at he
  exact (realized hp).lower hp ((Nat.le_div_iff_mul_le (by omega)).mpr he)

theorem log_earlier (hn : 2 ≤ n) (hk : Earlier n 1 k) :
    2*n+1 ≤ f (3240*k / Nat.log 2 n) := by
  apply log_bound hn
  exact Nat.div_le_div_right (by linarith only [hk.half])

#print axioms logarithmic
#print axioms log_bound
#print axioms log_sharp
#print axioms log_earlier
end Bounds609.Box
