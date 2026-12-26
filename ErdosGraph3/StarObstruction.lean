import ErdosGraph3.StarThree
import ErdosGraph3.StarThreeBounds

/-!
# The odd-integer obstruction at even degree, defect three

When the degree lies from an even square to five below
the following odd square, the bounds squeeze the odd sign
sum strictly between two consecutive odd integers.
-/

noncomputable section
namespace Bounds552
open SimpleGraph Real
open scoped Classical

theorem Three.exclude {t : ℝ} {a : ℤ} {j : ℕ} (ht : 47 ≤ t)
    (l : (2*(j : ℝ))^2 ≤ t^2+1) (h : t^2+1+5 ≤ (2*(j : ℝ)+1)^2)
    (ha : Odd a) (w : -t^2-14/5 < t*(a : ℝ) ∧ t*(a : ℝ) < -t^2+t-1/2) :
    False := by
  have p : 0 < t := by linarith
  have u : 2*(j : ℝ)*t ≤ t^2+1/2 := by linarith only [l,sq_nonneg (t-2*j)]
  have v : t^2+14/5 ≤ (2*(j : ℝ)+1)*t := by
    have g : (t^2+14/5)^2 ≤ ((2*(j : ℝ)+1)*t)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg t),
        pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 47) ht 2]
    exact le_of_sq_le_sq g (by positivity)
  have lo : -(2*(j : ℤ))-1 < a := by
    have z : -(2*(j : ℝ))-1 < a := by
      apply lt_of_mul_lt_mul_left _ p.le
      linarith only [w.1,v]
    exact_mod_cast z
  have hi : a < -(2*(j : ℤ))+1 := by
    have z : (a : ℝ) < -(2*(j : ℝ))+1 := by
      apply lt_of_mul_lt_mul_left _ p.le
      linarith only [w.2,u]
    exact_mod_cast z
  obtain ⟨b,hb⟩ := ha
  omega

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {m j : ℕ}

theorem Near.impossible_three (h : Near G m 3) (odd : Odd m) (large : 2209 ≤ m)
    (lo : (2*j)^2 ≤ m+1) (hi : m+1+5 ≤ (2*j+1)^2) : False := by
  let t := √(m : ℝ)
  have tm : t^2 = (m : ℝ) := sq_sqrt (Nat.cast_nonneg _)
  have b : 5 ≤ m := by omega
  have p : 0 ≤ t := sqrt_nonneg _
  have ht : 47 ≤ t := by
    have l : (2209 : ℝ) ≤ m := by exact_mod_cast large
    exact le_of_sq_le_sq (by linarith only [tm,l]) p
  have l : (2*(j : ℝ))^2 ≤ t^2+1 := by rw [tm]; exact_mod_cast lo
  have u : t^2+1+5 ≤ (2*(j : ℝ)+1)^2 := by rw [tm]; exact_mod_cast hi
  have evenN : Even (Fintype.card V) := by
    rw [h.size,add_assoc]
    exact (odd.add_one.mul_right _).add (by decide)
  obtain ⟨a,ha,bd⟩ := h.sign_test (by omega) evenN p tm
  apply Three.exclude ht l u ha
  have n : (Fintype.card V : ℝ) = Three.order t := by
    rw [h.size,Three.order,tm]
    push_cast
    rfl
  have s := h.three_crowd b odd
  have k := h.three_hubs b
  rw [n,← tm] at s k
  have y := h.three_second
  rw [n] at y
  rw [h.three_first odd,n,← tm] at bd
  push_cast at bd
  exact Three.window ht (Nat.cast_nonneg _) (Three.heavy_bound ht s)
    (second_nonneg G) (by linarith only [y,Three.hub_bound ht k]) bd

#print axioms Near.impossible_three
end Bounds552
