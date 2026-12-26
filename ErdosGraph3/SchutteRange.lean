import ErdosGraph3.SchutteProfile7

/-!
# Explicit thresholds for Schütte's tournament problem

Profiles at levels five through seven are valid from 100000 onwards.
Each conclusion below uses a fixed number of midpoint steps, then
switches to doubling. The power-of-two cutoffs round logarithms upward.
-/

noncomputable section
namespace Bounds902
open Sample Real

def logRate (N j : ℕ) : ℝ := (j:ℝ)*0.6931471808 / N

theorem from_profile {N j n k i u v : ℕ} {a b : ℝ}
    (base : ∀ {V : Type} [Fintype V] {G : V → V → Prop}, Good G n →
      100000 ≤ n → Fintype.card V ≤ n*2^n → Profile G n k a b)
    (hn : N ≤ n) (big : 100000 ≤ N) (hb : 0 ≤ b)
    (scale : N ≤ 2^j) (hj : 2 ≤ j) (small : k+i ≤ N) (frac : u ≤ v)
    (ok : (u:ℝ)*2^(k+i) ≤ v*grow (logRate N j) (1/N) (a-b*logRate N j) i) :
    u*n*2^n ≤ v*f n := by
  have pN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have eq : logRate N j * N = (j:ℝ)*0.6931471808 := div_mul_cancel₀ _ pN.ne'
  have two : (2:ℝ) ≤ j := by exact_mod_cast hj
  have le := uniform_log hn (by omega) scale eq.ge (by linarith only [eq,two])
  have h : 1 ≤ 1/(N:ℝ)*n := by
    rw [one_div,inv_mul_eq_div,one_le_div pN]
    exact Nat.cast_le.mpr hn
  refine propagate_bound (k := k) (i := i) (a := a-b*logRate N j) ?_
    (by omega) (small.trans hn) frac (by unfold logRate; positivity) le h ok
  intro V _ G T cap
  exact (base T (big.trans hn) cap).toFloor hb le

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

theorem uniform_77045 {n : ℕ} (hn : 100000 ≤ n) :
    77045 * n * 2^n ≤ 100000 * f n := by
  exact from_profile (j := 17) (i := 7) profile5 hn (by decide) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by norm_num [grow,logRate])

#print axioms uniform_77045

theorem uniform_771 {n : ℕ} (hn : 170000 ≤ n) :
    771 * n * 2^n ≤ 1000 * f n := by
  exact from_profile (j := 18) (i := 8) profile5 hn (by decide) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by norm_num [grow,logRate])

#print axioms uniform_771

theorem uniform_77155 {n : ℕ} (hn : 400000 ≤ n) :
    77155 * n * 2^n ≤ 100000 * f n := by
  exact from_profile (j := 19) (i := 8) profile6 hn (by decide) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by norm_num [grow,logRate])

#print axioms uniform_77155

theorem uniform_77187 {n : ℕ} (hn : 1000000 ≤ n) :
    77187 * n * 2^n ≤ 100000 * f n := by
  exact from_profile (j := 20) (i := 9) profile6 hn (by decide) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by norm_num [grow,logRate])

#print axioms uniform_77187

theorem uniform_772 {n : ℕ} (hn : 2350000 ≤ n) :
    772 * n * 2^n ≤ 1000 * f n := by
  exact from_profile (j := 22) (i := 9) profile7 hn (by decide) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by norm_num [grow,logRate])

#print axioms uniform_772

theorem uniform_7721 {n : ℕ} (hn : 9500000 ≤ n) :
    7721 * n * 2^n ≤ 10000 * f n := by
  exact from_profile (j := 24) (i := 11) profile7 hn (by decide) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by norm_num [grow,logRate])

#print axioms uniform_7721

theorem uniform_77214 {n : ℕ} (hn : 250000000 ≤ n) :
    77214 * n * 2^n ≤ 100000 * f n := by
  exact from_profile (j := 28) (i := 15) profile7 hn (by decide) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by norm_num [grow,logRate])

#print axioms uniform_77214

end Bounds902
