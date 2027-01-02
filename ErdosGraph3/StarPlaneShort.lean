import ErdosGraph3.StarPlaneConsecutive

/-!
# An explicit upper bound on the square-root shortfall

An interval of length y above √n gives a loss less than
y √n / (√n + y). Conversely any positive additive shortfall
forces an interval free even of prime powers.
-/

noncomputable section
namespace Bounds552.Plane
open Finset SimpleGraph
open scoped Classical

open Real Filter
open scoped Topology
variable {n N q m k d r : ℕ} {x y c ε : ℝ}

variable {p : ℕ} {α : ℝ}

theorem transfer (h : IsPrimePow q) (u : √(n:ℝ) ≤ q) (v : (q:ℝ) ≤ √(n:ℝ)+y) :
    (n:ℝ) + √(n:ℝ) - ramsey n < y * √(n:ℝ) / (√(n:ℝ)+y) := by
  have a : n ≤ q^2 := by
    have r := pow_le_pow_left₀ (sqrt_nonneg _) u 2
    rw [sq_sqrt (Nat.cast_nonneg _)] at r
    exact_mod_cast r
  have b := cast_pos h
  have d := b.trans_le v
  have m := div_le_div_of_nonneg_left (Nat.cast_nonneg n) b v
  have e : y * √(n:ℝ) / (√(n:ℝ)+y) = √(n:ℝ) - (n:ℝ)/(√(n:ℝ)+y) := by
    field_simp
    nlinarith only [sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  linarith only [e,m,lower_real h a]

theorem exclusion (h : IsPrimePow q) (u : √(n:ℝ) ≤ q)
    (z : (ramsey n:ℝ) ≤ n + √(n:ℝ) - c) :
    c < √(n:ℝ) ∧ (n:ℝ) / (√(n:ℝ)-c) < q := by
  have a : n ≤ q^2 := by
    have r := pow_le_pow_left₀ (sqrt_nonneg _) u 2
    rw [sq_sqrt (Nat.cast_nonneg _)] at r
    exact_mod_cast r
  have b := cast_pos h
  have v : (n:ℝ) / q < √(n:ℝ)-c := by linarith only [z,lower_real h a]
  have t := (div_nonneg (Nat.cast_nonneg n) b.le).trans_lt v
  refine ⟨by linarith only [t],(div_lt_iff₀ t).mpr ?_⟩
  rw [mul_comm]
  exact (div_lt_iff₀ b).mp v

theorem power_transfer (u : 0 ≤ α) (h : Gaps α) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) + √(n:ℝ) - ramsey n <
      (n:ℝ)^(α/2) * √(n:ℝ) / (√(n:ℝ)+(n:ℝ)^(α/2)) := by
  have v : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [v.eventually (interval u h)] with n i
  obtain ⟨q,g,a,b⟩ := i
  have e : (√(n:ℝ))^α = (n:ℝ)^(α/2) := by
    rw [sqrt_eq_rpow,← rpow_mul (Nat.cast_nonneg _),show (1:ℝ)/2*α = α/2 by ring]
  rw [e] at b
  exact transfer g a.le b
#print axioms transfer
#print axioms exclusion
#print axioms power_transfer
end Bounds552.Plane
