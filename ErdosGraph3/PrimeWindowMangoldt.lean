import ErdosGraph3.PrimeWindowPhase
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Positive coefficients on the line to the right of 1

Separate the L-series of the von Mangoldt function in
one residue class into damped nonnegative coefficients
and unit phases at the frequencies -log n.
-/

noncomputable section
namespace Bounds766.PrimeWindow
open MeasureTheory Real Filter Set
open scoped Topology Classical

open ArithmeticFunction.vonMangoldt

variable {q : ℕ} {a : ZMod q} {T u x d η : ℝ}

def posTerm (a : ZMod q) (d : ℝ) (n : ℕ) :=
  residueClass a n / n * exp (-d*log n)

def modes (a : ZMod q) (d t : ℝ) (n : ℕ) : ℂ :=
  ↑(posTerm a d n)*phase (-log n) t

def fullSum (a : ZMod q) (d t : ℝ) :=
  LSeries (fun n => ↑(residueClass a n)) (1+z d t)

lemma posTerm_nonneg (a : ZMod q) (d : ℝ) (n : ℕ) : 0 ≤ posTerm a d n :=
  mul_nonneg (div_nonneg (residueClass_nonneg a n) n.cast_nonneg) (exp_pos _).le

lemma log_nonneg_nat (n : ℕ) : 0 ≤ log n := by
  rcases Nat.eq_zero_or_pos n with h|h
  · simp [h]
  exact log_nonneg (by exact_mod_cast h)

lemma posTerm_le (a : ZMod q) (hd : 0 ≤ d) (n : ℕ) :
    posTerm a d n ≤ residueClass a n / n :=
  mul_le_of_le_one_right (div_nonneg (residueClass_nonneg a n) n.cast_nonneg)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (log_nonneg_nat n)))

lemma modes_norm (a : ZMod q) (d t : ℝ) (n : ℕ) :
    ‖modes a d t n‖ = posTerm a d n := by
  rw [modes,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (posTerm_nonneg a d n)]

lemma cpow_split {n : ℕ} (hn : n ≠ 0) (d t : ℝ) :
    ((n:ℂ)^(1+z d t))⁻¹ = (n:ℂ)⁻¹ * ↑(exp (-d*log n)) * phase (-log n) t := by
  have h : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  have e : - (Complex.log n * (1+z d t)) = -Complex.log n +
      ↑(-d*log n) + ↑(t*(-log n))*Complex.I := by
    simp only [Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_log n.cast_nonneg,
      Complex.ofReal_natCast,z]
    ring
  rw [Complex.cpow_def_of_ne_zero h,← Complex.exp_neg,e,Complex.exp_add,
    Complex.exp_add,Complex.exp_neg,Complex.exp_log h,Complex.ofReal_exp,phase]

lemma term_modes (a : ZMod q) (d t : ℝ) (n : ℕ) :
    LSeries.term (fun n => ↑(residueClass a n)) (1+z d t) n = modes a d t n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [modes,posTerm]
  rw [LSeries.term_of_ne_zero hn,div_eq_mul_inv,cpow_split hn,modes,posTerm,
    Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast,div_eq_mul_inv]
  ring

lemma one_lt (hd : 0 < d) (t : ℝ) : 1 < (1+z d t).re := by simp [hd]

lemma full_hasSum (a : ZMod q) (hd : 0 < d) (t : ℝ) :
    HasSum (modes a d t) (fullSum a d t) := by
  rw [← funext (term_modes a d t)]
  apply Summable.hasSum
  exact LSeriesSummable_of_abscissaOfAbsConv_lt_re
    ((abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast one_lt hd t))

lemma posTerm_sum (a : ZMod q) (hd : 0 < d) : Summable (posTerm a d) := by
  simpa only [modes_norm] using (full_hasSum a hd 0).summable.norm

#print axioms term_modes
#print axioms full_hasSum
#print axioms posTerm_sum
end Bounds766.PrimeWindow
