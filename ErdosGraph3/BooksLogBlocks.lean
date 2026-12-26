import ErdosGraph3.BooksHarmonic
import ErdosGraph3.BooksLogUnits

/-!
# Controlling the cost of short jumps

On the block [m+l,m+2l), sum 8/(i (log i)^p) to pay for
(l/m)/(log m)^p up to rounding. If l is of size m/(log m)^p,
the resulting allowance covers a quadratic duplication loss.
-/

noncomputable section
namespace Bounds600
open Finset Filter Real
variable {p : ℝ} {m i l x y : ℕ}

def width (p : ℝ) (m : ℕ) : ℕ := ⌊(m:ℝ)*unitLog p m⌋₊
def endpoint (p : ℝ) (x : ℕ) : ℕ := x+width p x

theorem width_le (p : ℝ) (m : ℕ) : (width p m : ℝ) ≤ m * unitLog p m :=
  Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (unit_nonneg _ _))

theorem width_lower (large : 2 ≤ (m:ℝ)*unitLog p m) :
    0 < width p m ∧ (m:ℝ)*unitLog p m ≤ 2*(width p m : ℝ) := by
  have u : (m:ℝ)*unitLog p m < (width p m : ℝ)+1 := Nat.lt_floor_add_one _
  have a : (0:ℝ) < width p m := by linarith
  exact ⟨Nat.cast_pos.mp a,by linarith⟩

theorem log_cost (hm : 1 < m) (big : p ≤ log m) (lo : m ≤ i) (hi : i ≤ 2*m) :
    unitLog p m ≤ 4*m*(unitLog p i/i) := by
  have pm : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have pi : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have d := width_increases hm big lo
  have h : (i:ℝ) ≤ 2*m := by exact_mod_cast hi
  rw [← mul_div_assoc,le_div_iff₀ pi]
  apply le_of_mul_le_mul_left _ pi
  have q := pow_le_pow_left₀ pi.le h 2
  linarith only [mul_le_mul_of_nonneg_right q (unit_nonneg p m),
    mul_le_mul_of_nonneg_left d (show 0 ≤ 4*(m:ℝ) by positivity)]

theorem block_cost (hm : 1 < m) (big : p ≤ log m) (hi : 2*l ≤ m) :
    (l:ℝ)*unitLog p m ≤ 4*m*∑ i ∈ block m l, unitLog p i/i := by
  have size : #(block m l) = l := by unfold block; rw [Nat.card_Ico]; omega
  rw [mul_sum]
  calc
    _ = ∑ _i ∈ block m l, unitLog p m := by rw [sum_const,nsmul_eq_mul,size]
    _ ≤ _ := by
      refine sum_le_sum fun i h => ?_
      obtain ⟨a,b⟩ := mem_Ico.mp h
      exact log_cost hm big (by omega) (by omega)

theorem block_square (hm : 1 < m) (big : p ≤ log m) (hi : 2*l ≤ m)
    (lo : (m:ℝ)*unitLog p m ≤ 2*l) :
    unitLog p m ^ 2 ≤ 8*∑ i ∈ block m l, unitLog p i/i := by
  have pm : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  apply le_of_mul_le_mul_left _ pm
  linarith only [mul_le_mul_of_nonneg_right lo (unit_nonneg p m),block_cost hm big hi]

theorem width_small (small : unitLog p m ≤ 1/4) : 2*width p m ≤ m := by
  have h := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α := ℝ) m)
  exact_mod_cast (show 2*(width p m : ℝ) ≤ m by linarith only [h,width_le p m])

theorem end_bound (hp : 0 < p) (hm : 1 < m) (small : unitLog p m ≤ 1/4)
    (hx : x ∈ block m (width p m)) (hy : y ≤ endpoint p x) :
    y ≤ 2*m ∧ (y:ℝ)-m ≤ 4*unitLog p m*m := by
  obtain ⟨a,b⟩ := mem_Ico.mp hx
  have c := width_small small
  have le : (x:ℝ) ≤ 2*m := by exact_mod_cast (show x ≤ 2*m by omega)
  have wx := (width_le p x).trans (mul_le_mul le (unit_decreases hp hm (by omega : m ≤ x))
    (unit_nonneg _ _) (by positivity))
  have xb : (x:ℝ) ≤ m+2*(width p m:ℝ) := by exact_mod_cast b.le
  have yx : (y:ℝ) ≤ x+(width p x:ℝ) := by unfold endpoint at hy; exact_mod_cast hy
  have yb : (y:ℝ)-m ≤ 4*unitLog p m*m := by linarith only [yx,wx,xb,width_le p m]
  have ml := mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α := ℝ) m)
  exact ⟨by exact_mod_cast (show (y:ℝ) ≤ 2*m by linarith only [yb,ml]),yb⟩

end Bounds600
