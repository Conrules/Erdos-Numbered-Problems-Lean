import ErdosGraph3.BipartitePaletteRecursive

/-!
# A coefficient for the error on an unbounded sequence

Write k = r+s. Then the cost in the quadratic term is at
most 2tks. The reserve lemma makes this at most c k √k for
any fixed c greater than 2√t.
-/

noncomputable section
namespace Bounds558.Palette
open Finset SimpleGraph Real
open scoped Classical

open Bounds766.PrimeWindow Filter
open scoped Topology
variable {k n s q r p t : ℕ} {a b c d u v : ℝ}

open Moment (R forced ceiling)

theorem unbounded (h : 1 ≤ t) (N : ℕ) : ∃ r ≥ N, IsPrimePow (t*r+1) := by
  obtain ⟨k,i,r,pr,l,_⟩ := ((eventually_ge_atTop N).and
    (field_window h (by norm_num : (0:ℝ) < 1) (by norm_num : (1:ℝ) < 2))).exists
  rw [mul_one] at l
  have j : t*k < t*r+1 := by exact_mod_cast l
  exact ⟨r,i.trans (Nat.le_of_mul_le_mul_left (Nat.le_of_lt_succ j) h),pr.isPrimePow⟩

lemma constant (h : 1 ≤ t) (w : 2*√(t:ℝ) < c) :
    1/√(t:ℝ) < c/(2*t) := by
  have j : 0 < (t:ℝ) := by exact_mod_cast h
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have y := mul_lt_mul_of_pos_right w (sqrt_pos_of_pos j)
  rw [mul_assoc,← sq,sq_sqrt j.le] at y
  rwa [one_mul]

lemma difference (h : 1 ≤ t) (w : 2*√(t:ℝ) < c)
    (e : (s:ℝ) ≤ c/(2*t)*√(r:ℝ))
    (j : r*(t*r+2) < R (r+s) 2 (t+1)) :
    (t:ℝ)*(r+(s:ℝ))^2 < R (r+s) 2 (t+1) + c*(r+(s:ℝ))*√(r+(s:ℝ)) := by
  have l : 0 < (t:ℝ) := by exact_mod_cast h
  have b : 0 < c := (by positivity : 0 < 2*√(t:ℝ)).trans w
  have p := e.trans (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (le_add_of_nonneg_right (Nat.cast_nonneg s))) (by positivity))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at p
  have z : (r:ℝ)*(t*r+2) < R (r+s) 2 (t+1) := by exact_mod_cast j
  linarith only [z,mul_le_mul_of_nonneg_right p (show 0 ≤ r+(s:ℝ) by positivity),
    Nat.cast_nonneg (α := ℝ) r,show 0 ≤ (t:ℝ)*s^2 by positivity]

#print axioms unbounded
#print axioms constant
#print axioms difference
end Bounds558.Palette
