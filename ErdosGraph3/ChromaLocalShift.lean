import ErdosGraph3.ChromaLocalRange

/-!
# An exponent gain from the clique deficit

A positive clique deficit D raises the exponent as though
the target size were K + 1 + D, up to a logarithmic cap.
The case d = 0 retains the full leading constant.
-/

noncomputable section
namespace Bounds87.Dense
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

open RamseyGaps.Spencer

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B U : Finset V} {x y : V} {n k m N j t d b : ℕ} {a c p q z ε : ℝ}

lemma logarithmic (p : 6 ≤ k+1) (v : 0 ≤ a) (w : k+1 ≤ n)
    (l : (d:ℝ) ≤ a*log (k+1:ℕ) + 2) :
    ((k+1:ℕ):ℝ)+d ≤ k+(a+3)*log n := by
  have b := log_le_log (Nat.cast_pos.mpr (Nat.succ_pos k)) (Nat.cast_le.mpr w)
  have g := mul_le_mul_of_nonneg_left b v
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [l,g,log_one (p.trans w)]

theorem shift (u : 0 < c) (g : c < √2 / exp 1) (v : 0 ≤ a) :
    ∀ᶠ K : ℕ in atTop, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (K:ℕ∞) ≤ G.chromaticNumber → eligible G K (a+3) →
      ∀ d : ℕ, (d:ℝ) ≤ a*log K + 2 →
      (d = 0 ∨ G.cliqueNum < K ∧ d ≤ K-G.cliqueNum+1) →
      c*K*2^(((K:ℝ)+d)/2) < diagonalGraphRamsey G := by
  have t : 0 ≤ a+3 := by positivity
  obtain ⟨N,q⟩ := eventually_atTop.1 (window u g t)
  filter_upwards [eventually_ge_atTop 6,eventually_ge_atTop N] with K p y V _ G h w d r l
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  obtain ⟨S,e,b⟩ := core_for (by omega) h w
  have i : k+1 ≤ #S := e.long
  have s : k+1+d ≤ #S := by
    rcases l with l|⟨a',f⟩
    · omega
    have := size_gain e a'
    omega
  have j := q (#S) (y.trans i) V G S k (((k+1:ℕ):ℝ)+d) e rfl
    (inside i t b) (by exact_mod_cast s) (logarithmic p v i r)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr i) u.le) (by positivity)) j

#print axioms logarithmic
#print axioms shift
end Bounds87.Dense
