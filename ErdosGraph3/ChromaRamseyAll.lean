import ErdosGraph3.ChromaRamseyDensity
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Erdős 87. A uniform range of epsilon

Use only the elementary diagonal Ramsey upper bound in
this comparison. The factor in the exponential is allowed
to equal the endpoint.
-/

noncomputable section
namespace Bounds87
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B : Finset V} {x y : V} {n k m l r t d b : ℕ} {a c p q ε : ℝ}

lemma power_cap (p : 0 < k) : 4 * diag k ≤ 4^k := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [pow_succ']
  refine Nat.mul_le_mul_left _ ((R_choose _ _).trans ((Nat.choose_le_two_pow _ _).trans ?_))
  rw [← two_mul,show 4 = (2:ℕ)^2 by decide,pow_mul]

variable [Fintype V]

theorem first_all (h : G.chromaticNumber = (k : ℕ∞)) (p : 0 < k) :
    (√2/4:ℝ)^k * diag k < diagonalGraphRamsey G := by
  have u : (1:ℝ) ≤ k := by exact_mod_cast p
  have v : 1/(k:ℝ) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  refine lt_of_lt_of_le ?_ (uniform h p)
  have t : (4:ℝ) * diag k ≤ 4^k := by exact_mod_cast power_cap p
  calc
    _ ≤ (√2/4:ℝ)^k * (4^k/4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (2:ℝ)^((k:ℝ)/2 - 2) := by
      have b : (√2:ℝ)^k = (2:ℝ)^((k:ℝ)/2) := by
        rw [sqrt_eq_rpow,←rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
        congr 1
        ring
      rw [rpow_sub (by norm_num : (0:ℝ) < 2),div_pow,b,rpow_two]
      field_simp
      ring
    _ < _ := rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

theorem erdos_87_epsilon (p : 1-√2/4 ≤ ε) (q : ε < 1) (hk : 0 < k)
    (h : G.chromaticNumber = (k : ℕ∞)) :
    (diagonalGraphRamsey G:ℝ) > (1-ε)^k * diag k :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith : 0 ≤ 1-ε) (by linarith) _) (by positivity))
    (first_all h hk)

#print axioms power_cap
#print axioms first_all
#print axioms erdos_87_epsilon
end Bounds87
