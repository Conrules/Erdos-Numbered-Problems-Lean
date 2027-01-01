import ErdosGraph3.ChromaInterpolateShort

/-!
# Between 21/16 and 14/9 times the palette size

Above the first range the mean degree alone suffices.
On this interval it exceeds the target by a positive linear
margin, since 10/63 − 3/19 = 1/1197.
-/

noncomputable section
namespace Bounds87.Dense
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

open RamseyGaps.Spencer

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B U : Finset V} {x y : V} {n k m N j t d b : ℕ} {a c p q z ε : ℝ}

lemma center (p : 21*k ≤ 16*n) (v : 9*n ≤ 14*k) :
    (10/63:ℝ)*k*n ≤ (n-(k:ℝ))*(2*k-n) := by
  have u : 21*(k:ℝ) ≤ 16*n := by exact_mod_cast p
  have w : 9*(n:ℝ) ≤ 14*k := by exact_mod_cast v
  have t : 0 ≤ (14*(k:ℝ)-9*n)*(7*n-9*k) := mul_nonneg
    (by linarith only [w]) (by linarith only [u,Nat.cast_nonneg (α := ℝ) k])
  linarith only [t]

lemma center_gain (h : Critical G S k) (p : 21*k ≤ 16*#S) (v : 9*#S ≤ 14*k) :
    ((k:ℝ)+10/63*k-1)*#S ≤ 2*(mass G S:ℝ) := by
  obtain ⟨t,w⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ #S from h.long)
  have i : (#S:ℝ)*(k+t) ≤ 2*(mass G S:ℝ) + 2*t*(t+1) := by
    exact_mod_cast Separator.near_complete h w
  have e := center p v
  rw [w] at i e ⊢
  push_cast at i e ⊢
  linarith only [i,e,Nat.cast_nonneg (α := ℝ) t]

theorem center_bound (g : c < √2 / exp 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (V : Type) [Fintype V] (G : SimpleGraph V)
      (S : Finset V) (k : ℕ), Critical G S k → #S = n → 21*k ≤ 16*n → 9*n ≤ 14*k →
      c*n*2^(((k+1:ℕ):ℝ)/2 + 3*k/38) < diagonalGraphRamsey G := by
  filter_upwards [eventually_ge_atTop 6,log_small (show (0:ℝ) < 1/24000 by norm_num)]
    with n p r V _ G S k h b w y
  subst n
  have i : 9*(#S:ℝ) ≤ 14*k := by exact_mod_cast y
  have z := center_gain h w y
  rw [show ((k+1:ℕ):ℝ)/2 + 3*k/38 = (((k+1:ℕ):ℝ)+3*k/19)/2 by ring]
  apply surplus p g
  apply dense_log S (by omega)
  have x : ((k+1:ℕ):ℝ)+3*k/19 + 6*log #S ≤ k+(10/63:ℝ)*k-1 := by
    push_cast
    linarith only [r,i,log_one p]
  linarith only [z,mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α := ℝ) (#S))]

#print axioms center
#print axioms center_gain
#print axioms center_bound
end Bounds87.Dense
