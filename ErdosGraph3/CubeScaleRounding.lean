import ErdosGraph3.CubeScaleSpare

/-!
# Rounding the active fraction from above

Replicate m base directions to get m times k directions.
The first ceil(tk) copies of each base direction are active.
Both the error from rounding and the extra diagonal terms
cost at most a constant times k for a fixed starting model.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Scale

open Bounds86.Shape Bounds86.Dense Bounds86.Sweep

variable {m n d k : ℕ} {f : Rules (Fin m)} {D : Plan m n d} {i j : Fin n}
  {p q t : ℝ}

theorem balance (D : Plan m (m*k) d) :
    (m:ℝ)*d + D.spare.card = (m:ℝ)*k := by exact_mod_cast D.add_sizes

theorem rounded_mass (hn : 2 ≤ m*k) (D : Plan m (m*k) d)
    (hp : 1/2 ≤ p) (u : p*m ≤ mass f) (a : t*k ≤ d) :
    (1/2+t*(p-1/2))*((m*k:ℕ):ℝ) ≤ mass (fill D f) := by
  rw [fill_mass hn,Nat.cast_mul]
  have v := mul_le_mul_of_nonneg_right a
    (mul_nonneg (sub_nonneg.mpr hp) (Nat.cast_nonneg (α := ℝ) m))
  linarith only [v,balance D,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) d)]

theorem rounded_area (hn : 2 ≤ m*k) (D : Plan m (m*k) d) (v : Blind univ f)
    (a : t*k ≤ d) (l : (d:ℝ) ≤ t*k + 1) (b : d ≤ k) :
    area (fill D f) ≤ t^2 * k^2 * area f + (2*(m:ℝ)^2+m)*k := by
  rw [fill_area hn v]
  have e : (d:ℝ) ≤ k := by exact_mod_cast b
  have z : (d:ℝ)^2 ≤ t^2*k^2 + 2*k := by
    have w := mul_le_mul_of_nonneg_left
      (show (d:ℝ) + t*k ≤ 2*k by linarith only [a,e]) (sub_nonneg.mpr a)
    have y := mul_le_mul_of_nonneg_right
      (show (d:ℝ)-t*k ≤ 1 by linarith only [l]) (show (0:ℝ) ≤ 2*k by positivity)
    linarith only [w,y]
  linarith only [mul_le_mul_of_nonneg_right z (area_nn f),
    mul_le_mul_of_nonneg_left (area_le f) (by positivity : (0:ℝ) ≤ 2*k),
    balance D,mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) d),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) k)]

theorem finite (hm : 0 < m) (hk : 2 ≤ k) (ht : 0 < t) (lt : t ≤ 1)
    (hp : 1/2 ≤ p) (b : Blind univ f) (u : p*m ≤ mass f) :
    profile (1/2+t*(p-1/2))*m^2*k^2 ≤ t^2*k^2*area f + (2*(m:ℝ)^2+m)*k := by
  let d := ⌈t*k⌉₊
  have hn : 2 ≤ m*k := hk.trans (Nat.le_mul_of_pos_left _ hm)
  have a : t*k ≤ d := Nat.le_ceil _
  have hk' : 0 < k := by omega
  have hd : 0 < d := by
    have r : (0:ℝ) < d := (by positivity : (0:ℝ) < t*k).trans_le a
    exact_mod_cast r
  have c : d ≤ k := Nat.ceil_le.mpr (by
    simpa using mul_le_mul_of_nonneg_right lt (Nat.cast_nonneg (α := ℝ) k))
  let D := plan hm hd (Nat.mul_le_mul_left m c)
  have r := (Shape.test (by omega : 0 < m*k) (fill_blind b D)
    (rounded_mass hn D hp u a)).trans
    (rounded_area hn D b a (Nat.ceil_lt_add_one (by positivity)).le c)
  rw [Nat.cast_mul,mul_pow,← mul_assoc] at r
  exact r

end Scale

#print axioms Scale.rounded_mass
#print axioms Scale.rounded_area
#print axioms Scale.finite
end Bounds86
