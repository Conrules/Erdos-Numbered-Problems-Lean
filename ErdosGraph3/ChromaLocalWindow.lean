import ErdosGraph3.ChromaLocalSurplus

/-!
# Uniform gain almost up to twice the chromatic number

For any fixed b ≥ 0 we can retain b log n extra vertices
in the exponent, capped by the order of the core. The
remaining restriction is a logarithmic gap to twice k.
-/

noncomputable section
namespace Bounds87.Dense
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

open RamseyGaps.Spencer

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B U : Finset V} {x y : V} {n k m N j t d b : ℕ} {a c p q z ε : ℝ}

theorem window (u : 0 < c) (g : c < √2 / exp 1) (v : 0 ≤ a) :
    ∀ᶠ n : ℕ in atTop, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (S : Finset V)
      (k : ℕ) (z : ℝ), Critical G S k → #S = n → (n:ℝ)+4*(a+6)*log n ≤ 2*k →
      z ≤ n → z ≤ k + a*log n → c*n*2^(z/2) < diagonalGraphRamsey G := by
  filter_upwards [eventually_ge_atTop 6,close g (show 0 ≤ 4*(a+6) by positivity)]
    with n p j V _ G S k z h b w y m
  subst n
  obtain ⟨t,f⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ #S from h.long)
  rcases le_or_gt (t:ℝ) (4*(a+6)*log #S) with l|l
  · refine lt_of_le_of_lt ?_ (j V G S k t h rfl f l)
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith only [y])) (by positivity)
  have r : 2 ≤ t := by
    have q : 1 ≤ log #S := log_one p
    have o : (2:ℝ) ≤ t := by nlinarith only [q,v,l]
    exact_mod_cast o
  have i := middle h f r (show 4*((a+6)*log #S) ≤ t by linarith only [l])
    (by linarith only [w])
  apply surplus p g
  refine le_trans ?_ i
  exact sub_le_sub_right (mul_le_mul_of_nonneg_right
    (by linarith only [m]) (log_nonneg (by norm_num))) _

#print axioms window
end Bounds87.Dense
