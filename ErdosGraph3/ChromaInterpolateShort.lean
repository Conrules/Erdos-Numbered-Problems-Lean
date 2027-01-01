import ErdosGraph3.ChromaInterpolateSquare

/-!
# Interpolation near the clique order

When n ≤ 21k/16 the mean degree gains 11t/21, where
t = n−k−1. We can keep 14t/27 and the whole linear factor
by using the local lemma when t is small.
-/

noncomputable section
namespace Bounds87.Dense
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

open RamseyGaps.Spencer

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B U : Finset V} {x y : V} {n k m N j t d b : ℕ} {a c p q z ε : ℝ}

theorem short_gain (u : 0 < c) (g : c < √2 / exp 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (V : Type) [Fintype V] (G : SimpleGraph V)
      (S : Finset V) (k t : ℕ), Critical G S k → #S = n → n = k+1+t → 16*n ≤ 21*k →
      c*n*2^(((k+1:ℕ):ℝ)/2 + 7*t/27) < diagonalGraphRamsey G := by
  filter_upwards [eventually_ge_atTop 6,close g (show (0:ℝ) ≤ 1323 by norm_num)]
    with n p j V _ G S k t h b w y
  subst n
  rcases le_or_gt (t:ℝ) (1323*log #S) with l|l
  · refine lt_of_le_of_lt ?_ (j V G S k t h rfl w l)
    have a : (#S:ℝ) = ((k+1:ℕ):ℝ)+t := by exact_mod_cast w
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith only [a,Nat.cast_nonneg (α := ℝ) t])) (by positivity)
  have i : 16*(#S:ℝ) ≤ 21*k := by exact_mod_cast y
  have z := h.density w (a := 11/21) (by linarith only [i])
  rw [show ((k+1:ℕ):ℝ)/2 + 7*t/27 = (((k+1:ℕ):ℝ)+14*t/27)/2 by ring]
  apply surplus p g
  apply dense_log S (by omega)
  have x : ((k+1:ℕ):ℝ)+14*t/27 + 6*log #S ≤ k+(11/21:ℝ)*t := by
    push_cast
    linarith only [l,log_one p]
  linarith only [z,mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α := ℝ) (#S))]

#print axioms short_gain
end Bounds87.Dense
