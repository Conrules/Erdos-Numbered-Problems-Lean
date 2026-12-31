import ErdosGraph3.ShadowAngleUpper

/-!
# The gain survives trimming and rescaling

If the untrimmed uniformity is r, the saving after
multiplication by r⁴ is at least k−3−3(k−3)/(k−1).
-/

noncomputable section
namespace Bounds1178.Angles
open Finset Bounds810 Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H B S E F L M N : Finset (Finset V)}
  {A C : Finset (Finset V × Finset V)} {h k κ n r : ℕ}
  {e f g j l D : Finset V} {i x y z u v : V} {p : Finset V × Finset V}
  {ε δ : ℝ}

open Trim

lemma saving (t : n ≤ r) (q : 3 ≤ n) (p : 4 ≤ k) :
    ((k:ℝ)-3)-ratio (k-3) + (r:ℝ)^4 * density n k ≤
      ((k:ℝ)-3) * ((r:ℝ)^4*leading n) := by
  have a : 3 ≤ (n:ℝ) := by exact_mod_cast q
  have b : (n:ℝ) ≤ (r:ℝ) := by exact_mod_cast t
  have c : 0 < (n:ℝ) - 1 := by linarith
  have d : 0 < (n:ℝ) := by linarith
  have w : (n:ℝ)^2*(n-1)^2 ≤ (r:ℝ)^4 := by
    rw [show (r:ℝ)^4 = (r:ℝ)^2 * (r:ℝ)^2 by ring]
    exact mul_le_mul (pow_le_pow_left₀ d.le b 2)
      (pow_le_pow_left₀ c.le (by linarith) 2) (sq_nonneg _) (sq_nonneg _)
  have z : 0 ≤ (k:ℝ)-3-ratio (k-3) := by
    apply sub_nonneg.mpr
    have y := ratio_le (k-3)
    rwa [Nat.cast_sub (by omega : 3 ≤ k),Nat.cast_ofNat] at y
  have i := mul_le_mul_of_nonneg_right w
    (div_nonneg z (mul_nonneg (sq_nonneg (n:ℝ)) (sq_nonneg ((n:ℝ)-1))))
  rw [mul_div_cancel₀ _ (by positivity)] at i
  linarith only [i,congrArg (fun x => (r:ℝ)^4*x) (exact_gain q p)]

def asymptotic (k : ℕ) := ((k:ℝ)-3)/2+ratio (k-3)

lemma scaled (p : 4 ≤ k) (q : 2*loss k+3 ≤ r) :
    (r:ℝ)^4 * density (↑(r-loss k : ℕ)) k ≤
      asymptotic k + ((k:ℝ)-3) * ((9+68*loss k)/↑(r-loss k : ℕ)) := by
  have a := shift (s := ↑(r-loss k : ℕ)) (t := loss k)
    (by exact_mod_cast (show 3 ≤ r-loss k by omega)) (by positivity)
    (by exact_mod_cast (show loss k ≤ r-loss k by omega))
  rw [← Nat.cast_add,Nat.sub_add_cancel (by omega : loss k ≤ r)] at a
  have y : 0 ≤ (k:ℝ)-3 := sub_nonneg.mpr (by exact_mod_cast (show 3 ≤ k by omega))
  have t := saving (Nat.sub_le r (loss k)) (by omega) p
  unfold asymptotic
  linarith only [t,mul_le_mul_of_nonneg_left a y]

#print axioms saving
#print axioms scaled
end Bounds1178.Angles
