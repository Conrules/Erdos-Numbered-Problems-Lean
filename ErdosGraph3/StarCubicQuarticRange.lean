import ErdosGraph3.StarCubicFine

/-!
# No feasible values in the quartic test

All numerical bounds are rational. The sign count must
be −2, whence the combined contribution is at least
83450. The exterior estimate forces s below 69 and the
upper bounds on the two remaining moments contradict
this lower bound.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

lemma quart_interval {t w : ℝ} (ht : 5 ≤ t) (e : t^2 = 28)
    (p : 0 ≤ w) (u : w ≤ 340000) {a : ℤ}
    (v : |351232*t*(a:ℝ) + 15212127/4 - w| ≤ 2448) :
    83450 ≤ w ∧ w ≤ 89000 := by
  have l : 5291/1000 ≤ t := by nlinarith only [e,ht]
  have r : t ≤ 529155/100000 := by nlinarith only [e,ht]
  rw [abs_le] at v
  have one : a = -2 := by
    by_contra n
    have b : a ≤ -3 ∨ -1 ≤ a := by omega
    rcases b with b|b
    · have q : (a:ℝ) ≤ -3 := by exact_mod_cast b
      linarith only [v,l,p,mul_le_mul_of_nonneg_left q (show 0 ≤ t by linarith only [ht])]
    have q : -1 ≤ (a:ℝ) := by exact_mod_cast b
    linarith only [v,r,u,mul_le_mul_of_nonneg_left q (show 0 ≤ t by linarith only [ht])]
  rw [one,Int.cast_neg,Int.cast_ofNat] at v
  constructor <;> linarith only [l,r,v]

lemma quart_exclusion {s z u : ℝ} (p : 0 ≤ s) (q : s ≤ 816)
    (ext : 14*29*s ≤ s*(s+28) + 24*816 + 25*s)
    (zl : 0 ≤ z) (zu : z+5*s ≤ 14*816)
    (ul : 0 ≤ u) (uu : u ≤ 3*(2*s)+36*816) {t : ℝ}
    (ht : 5 ≤ t) (e : t^2 = 28) {a : ℤ}
    (v : |351232*t*(a:ℝ) + 15212127/4 - (336*s+5*z+5/32*u)| ≤ 2448) :
    False := by
  obtain ⟨l,r⟩ := quart_interval (w := 336*s+5*z+5/32*u) ht e (by linarith only [p,zl,ul])
    (by linarith only [q,p,zu,uu]) v
  have b : s ≤ 265 := by linarith only [r,zl,ul]
  have c : s < 69 := by
    by_contra! j
    linarith only [ext,mul_nonneg (sub_nonneg.mpr j) (sub_nonneg.mpr b),j]
  linarith only [c,zu,uu,l]
#print axioms quart_interval
#print axioms quart_exclusion
end Bounds552.Cubic
