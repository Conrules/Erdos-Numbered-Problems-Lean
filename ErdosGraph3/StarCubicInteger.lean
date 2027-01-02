import ErdosGraph3.StarCubicInequalities

/-!
# The last possible offset and its smallest order

Nonsquareness of m−3 follows from spacing of consecutive
squares. Between m+6 and m+10 only one even integer remains.
If that number is four times an odd square and m≥30,
then in fact m≥92.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

lemma not_square {m : ℕ} {a : ℤ} (l : 30 ≤ m)
    (r : (m:ℝ)+4 < 4*(a:ℝ)^2 ∧ 4*(a:ℝ)^2 < m+10) : ¬ IsSquare (m-3) := by
  have b : (m:ℤ)+4 < 4*a^2 ∧ 4*a^2 < m+10 := by exact_mod_cast r
  rintro ⟨k,e⟩
  have i : (m:ℤ) = (k:ℤ)^2 + 3 := by
    exact_mod_cast (show m = k^2+3 by rw [sq,← e]; omega)
  have j : (6:ℤ) ≤ k := by
    have w : (30:ℤ) ≤ m := by exact_mod_cast l
    by_contra! g
    have pk : (k:ℤ) ≤ 5 := by omega
    nlinarith only [i,w,pow_le_pow_left₀ (Int.natCast_nonneg k) pk 2]
  have v : (k:ℤ) < |2*a| := by
    by_contra! g
    nlinarith only [b.1,i,sq_abs (2*a),pow_le_pow_left₀ (abs_nonneg _) g 2]
  have u : (k:ℤ)+1 ≤ |2*a| := by omega
  nlinarith only [b.2,i,j,sq_abs (2*a),pow_le_pow_left₀
    (show (0:ℤ) ≤ (k:ℤ)+1 by omega) u 2]

lemma only_eight {m : ℕ} {a : ℤ} (l : 30 ≤ m) (ev : Even m) (z : Odd a)
    (i : (m:ℝ)+6 < 4*(a:ℝ)^2) (j : 4*(a:ℝ)^2 < m+10) :
    (m:ℤ)+8 = 4*a^2 ∧ 92 ≤ m := by
  have r : (m:ℤ)+6 < 4*a^2 := by exact_mod_cast i
  have s : 4*a^2 < (m:ℤ)+10 := by exact_mod_cast j
  obtain ⟨k,w⟩ := ev
  have f : (m:ℤ)+8 = 4*a^2 := by omega
  refine ⟨f,?_⟩
  by_contra! bad
  obtain ⟨d,y⟩ := z
  have t : |a| ≤ 4 := by
    by_contra! u
    have v : (5:ℤ) ≤ |a| := by omega
    have h : (m:ℤ) ≤ 91 := by omega
    nlinarith only [f,h,sq_abs a,pow_le_pow_left₀ (by norm_num) v 2]
  have v : |a| ≤ 3 := by
    rw [abs_le] at t ⊢
    omega
  have g : (30:ℤ) ≤ m := by omega
  nlinarith only [f,g,sq_abs a,pow_le_pow_left₀ (abs_nonneg a) v 2]
#print axioms not_square
#print axioms only_eight
end Bounds552.Cubic
