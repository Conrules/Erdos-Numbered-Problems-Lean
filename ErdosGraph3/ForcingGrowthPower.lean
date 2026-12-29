import ErdosGraph3.ForcingGrowthFinite
import Mathlib.Analysis.Asymptotics.Defs

/-!
# Recovering real asymptotic estimates from finite power bounds

We state growth for the forcing threshold itself, absorbing the
one-edge shift in the finite lower bound. The fixed minimum is
cast to a natural via ENat.toNat only for feasible parameters.
-/

noncomputable section
namespace Bounds766.Growth
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven Bounds766.Brown
open scoped Classical

open Filter Asymptotics
variable {u v C D : ℕ}

lemma root_le {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) (h : v ≠ 0)
    (w : x^v ≤ (C:ℝ)*y^v) : x ≤ ((C:ℝ)+1)*y := by
  apply (pow_le_pow_iff_left₀ a (by positivity) h).mp
  rw [mul_pow]
  exact w.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
    (le_self_pow₀ (by have := Nat.cast_nonneg (α := ℝ) C; linarith) h)) (by positivity))

lemma real_power (h : v ≠ 0) (n : ℕ) : ((n:ℝ)^((u:ℝ)/v))^v = (n:ℝ)^u := by
  rw [← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ (by exact_mod_cast h),
    Real.rpow_natCast]

lemma sandwich {a b : ℕ → ℕ} (h : v ≠ 0)
    (p : ∀ᶠ n : ℕ in atTop, n^u ≤ C*(a n-1)^v ∧ a n-1 ≤ b n ∧ (b n)^v ≤ D*n^u) :
    ((fun n => (a n:ℝ)) =Θ[atTop] (fun n : ℕ => (n:ℝ)^((u:ℝ)/v))) ∧
    ((fun n => (b n:ℝ)) =Θ[atTop] (fun n : ℕ => (n:ℝ)^((u:ℝ)/v))) := by
  have both : ∀ᶠ n : ℕ in atTop,
      let t := (n:ℝ)^((u:ℝ)/v)
      (a n:ℝ) ≤ 2*((D:ℝ)+1)*t ∧ t ≤ ((C:ℝ)+1)*a n ∧
      (b n:ℝ) ≤ ((D:ℝ)+1)*t ∧ t ≤ ((C:ℝ)+1)*b n := by
    filter_upwards [p,eventually_ge_atTop 1] with n t hn
    obtain ⟨l,m,r⟩ := t
    have j : 2 ≤ a n := by
      by_contra! bad
      have e : a n-1 = 0 := by omega
      rw [e,zero_pow h,mul_zero] at l
      exact (Nat.pow_pos (by omega : 0 < n)).not_ge l
    have s : (n:ℝ)^((u:ℝ)/v) ≤ ((C:ℝ)+1)*((a n-1:ℕ):ℝ) := by
      apply root_le (by positivity) (by positivity) h
      rw [real_power h]
      exact_mod_cast l
    have z : (b n:ℝ) ≤ ((D:ℝ)+1)*((n:ℝ)^((u:ℝ)/v)) := by
      apply root_le (by positivity) (by positivity) h
      rw [real_power h]
      exact_mod_cast r
    have w : (a n:ℝ) ≤ 2*b n := by exact_mod_cast (show a n ≤ 2*b n by omega)
    refine ⟨by linarith only [w,z],s.trans ?_,z,s.trans ?_⟩
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le (a n) 1) (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast m) (by positivity)
  refine ⟨⟨IsBigO.of_bound (2*((D:ℝ)+1)) ?_,IsBigO.of_bound ((C:ℝ)+1) ?_⟩,
    ⟨IsBigO.of_bound ((D:ℝ)+1) ?_,IsBigO.of_bound ((C:ℝ)+1) ?_⟩⟩
  all_goals
    filter_upwards [both] with n q
    simp only [Real.norm_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) _) _)]
    first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2

#print axioms root_le
#print axioms real_power
#print axioms sandwich
end Bounds766.Growth
