import ErdosGraph3.LocalGirthGain

/-!
# A log-enhanced finite lower bound for Erdős 667

The main coefficient of n^(1−1/k) log n is m^(1/k)/k, with
m = 1 if 2k ≤ p and m = 2 if 2k+1 ≤ p. We include an explicit
error term and a threshold on n.
-/

noncomputable section
namespace Bounds667.Growth
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u w : V} {n N m k p q r t a b d i j : ℕ}

lemma divide_radius (_u : 1 ≤ m) (i : 1 ≤ n) (k : ℕ) :
    (n:ℝ) / radius m k n = (m:ℝ) ^ (1/(k:ℝ)) * (n:ℝ) ^ (1-1/(k:ℝ)) := by
  have r : 0 < (n:ℝ) := Nat.cast_pos.mpr i
  rw [radius,Real.div_rpow r.le (Nat.cast_nonneg _),Real.rpow_sub r,Real.rpow_one,div_div_eq_mul_div]
  ring

theorem penultimate_finite (a : Allow (p+2) k m) (t : 2 ≤ p) (b : 1 ≤ k)
    (i : 1 ≤ n) (w : m*p^k ≤ n) :
    (m:ℝ) ^ (1/(k:ℝ)) * (n:ℝ) ^ (1-1/(k:ℝ)) *
      ((log n - log m) / k - log ((p:ℝ)+2)) ≤ (H (p+2) ((p+1).choose 2) n:ℝ) := by
  rw [← divide_radius a.pos i,div_mul_eq_mul_div,div_le_iff₀ (radius_pos a.pos i k),mul_comm
    (H (p+2) ((p+1).choose 2) n:ℝ)]
  exact scale_bound a t b i w

theorem explicit (a : Allow p k m) (t : 4 ≤ p) (b : 1 ≤ k)
    (i : 1 ≤ n) (w : m*(p-2)^k ≤ n) :
    (m:ℝ) ^ (1/(k:ℝ)) * (n:ℝ) ^ (1-1/(k:ℝ)) *
      ((log n - log m) / k - log p) ≤ (H p ((p-1).choose 2) n:ℝ) := by
  have e : p-2+2 = p := by omega
  have f := penultimate_finite (p := p-2) (m := m) (by rwa [e]) (by omega) b i w
  rw [e,show p-2+1=p-1 by omega,show (↑(p-2:ℕ):ℝ)+2 = p by exact_mod_cast e] at f
  exact f
#print axioms divide_radius
#print axioms penultimate_finite
#print axioms explicit
end Bounds667.Growth
