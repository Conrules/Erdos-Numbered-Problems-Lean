import ErdosGraph3.StarWindow
import ErdosGraph3.StarFive

/-!
# The sign obstruction on an integer interval

For even m >= 4096 in the indicated intervals the order
m^2+m+6 cannot support a four-cycle-free graph of minimum
degree m+1. Both endpoints are included.
-/

noncomputable section
namespace Bounds552
open Finset SimpleGraph Real
open scoped Classical

namespace Five

theorem exclude {t : ℝ} {a : ℤ} {j : ℕ} (ht : 64 ≤ t)
    (l : (4*(j : ℝ))^2+10 ≤ t^2) (h : t^2+16 ≤ (4*(j : ℝ)+2)^2)
    (ha : Odd a)
    (w : -t^2/2-7/2 < t*(a : ℝ) ∧ t*(a : ℝ) < -t^2/2+t+5/2) :
    False := by
  have p : 0 < t := by linarith
  have u : 4*(j : ℝ)*t+5 ≤ t^2 := by
    linarith only [l,sq_nonneg (t-4*j)]
  have v : t^2+7 ≤ (4*(j : ℝ)+2)*t := by
    have g : (t^2+7)^2 ≤ ((4*(j : ℝ)+2)*t)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg t),
        pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 64) ht 2]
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

end Five

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {m j : ℕ}

theorem Near.impossible_five (h : Near G m 5) (ev : Even m) (large : 4096 ≤ m)
    (lo : (4*j)^2+10 ≤ m) (hi : m+16 ≤ (4*j+2)^2) : False := by
  let t := √(m : ℝ)
  have tm : t^2 = (m : ℝ) := sq_sqrt (Nat.cast_nonneg _)
  have b : 5 < m := by omega
  have p : 0 ≤ t := sqrt_nonneg _
  have ht : 64 ≤ t := by
    have l : (4096 : ℝ) ≤ m := by exact_mod_cast large
    exact le_of_sq_le_sq (by linarith only [tm,l]) p
  have l : (4*(j : ℝ))^2+10 ≤ t^2 := by rw [tm]; exact_mod_cast lo
  have u : t^2+16 ≤ (4*(j : ℝ)+2)^2 := by rw [tm]; exact_mod_cast hi
  have evenN : Even (Fintype.card V) := by
    rw [h.size,add_assoc]
    exact (ev.mul_left _).add (by decide)
  obtain ⟨a,ha,bd⟩ := h.sign_test b evenN p tm
  apply Five.exclude ht l u ha
  have n : (Fintype.card V : ℝ) = Five.order t := by
    rw [h.size,Five.order,tm]
    push_cast
    rfl
  have s := h.five_crowd b ev
  rw [n,← tm] at s
  have y := h.five_second b ev
  rw [n] at y
  rw [h.five_first b ev,n,← tm] at bd
  push_cast at bd
  exact Five.window ht (Nat.cast_nonneg _) (Five.cap_bound ht s) (second_nonneg G) y bd

#print axioms Near.impossible_five
end Bounds552
