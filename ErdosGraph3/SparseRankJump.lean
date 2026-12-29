import ErdosGraph3.SparseRankLower
import ErdosGraph3.BipartiteCountJump

/-!
# Erdős 766. Separation even at equal exponents

If an upper power bound for the earlier edge count has
exponent at most 2−b/a, the logarithmic factor makes the
later threshold eventually larger by every fixed factor.
The two quantifier orders can even be compared crosswise.
-/

noncomputable section
namespace Bounds766.Rank
open Finset Bounds766.Occupancy
open scoped Classical

open SimpleGraph Filter Bounds766.Growth
open scoped ENat

variable {a b r k l n m s t u v C : ℕ}

lemma grow (hb : 0 < b) (ab : b < a) (hv : v ≠ 0)
    (e : (u:ℝ)/v ≤ 2-(b:ℝ)/a)
    (h : ∀ᶠ n : ℕ in atTop, (fixed n (2+b) l)^v ≤ C*n^u) (c : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      c*(fixed n (2+b) l+1) < forcingNumber n (2+b) (a+1)-1 := by
  filter_upwards [h,exceeds_power hb ab ((c:ℝ)*(C+2)),eventually_ge_atTop 1] with n w j hn
  have pos : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have m : (fixed n (2+b) l:ℝ) ≤ ((C:ℝ)+1)*(n:ℝ)^((u:ℝ)/v) := by
    apply root_le (by positivity) (by positivity) hv
    rw [real_power hv]
    exact_mod_cast w
  have g : (fixed n (2+b) l:ℝ)+1 ≤ ((C:ℝ)+2)*(n:ℝ)^(2-(b:ℝ)/a) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le pos e)
      (by positivity : 0 ≤ (C:ℝ)+2))
    linarith only [m,Real.one_le_rpow pos (by positivity : 0 ≤ (u:ℝ)/v)]
  rw [mul_assoc] at j
  exact_mod_cast (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α := ℝ) c)).trans_lt j

theorem jump (hb : 0 < b) (ab : b < a) (hv : v ≠ 0)
    (e : (u:ℝ)/v ≤ 2-(b:ℝ)/a) (fit : l ≤ (2+b).choose 2)
    (h : ∀ᶠ n : ℕ in atTop, (fixed n (2+b) l)^v ≤ C*n^u) :
    Count.Jump (2+b) l (a+1) := by
  intro c
  filter_upwards [grow hb ab hv e h c] with n w
  obtain ⟨H,_,z⟩ := minimum n fit
  rw [fixed,← z,ENat.toNat_natCast] at w
  have d : forcingNumber n (2+b) l-1 ≤ extremalNumber n H := by
    exact_mod_cast (variable_le_fixed n _ _).trans z.ge
  refine ⟨(Nat.mul_le_mul_left c (Nat.sub_le_iff_le_add.mp d)).trans_lt
    (w.trans_le (Nat.sub_le ..)),?_⟩
  rw [← z]
  apply lt_of_lt_of_le _ (variable_le_fixed ..)
  exact_mod_cast (Nat.mul_le_mul_left c (Nat.le_succ _)).trans_lt w

#print axioms grow
#print axioms jump
end Bounds766.Rank
