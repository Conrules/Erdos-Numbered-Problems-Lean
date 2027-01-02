import ErdosGraph3.StarPlaneShort

/-!
# Using one prime on the left of each large real number

An input of the form [x−x^α,x] suffices with no rescaling
of the coefficient. The deep analytic input is an explicit
hypothesis throughout this module.
-/

noncomputable section
namespace Bounds552.Plane
open Finset SimpleGraph
open scoped Classical

open Real Filter
open scoped Topology
variable {n N q m k d r : ℕ} {x y c ε : ℝ}

variable {p : ℕ} {α : ℝ}

def LeftIntervals (α : ℝ) : Prop :=
  ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x - x^α ≤ p ∧ (p:ℝ) ≤ x

lemma tilt (i : 1 < x) (j : α < 1) :
    let y := x^2/(x-x^α)
    x ≤ y ∧ x ≤ y - y^α := by
  let y := x^2/(x-x^α)
  have a : 0 < x := by linarith
  have b : 0 < x-x^α := sub_pos.mpr (by simpa using rpow_lt_rpow_of_exponent_lt i j)
  have c : x ≤ y := by
    unfold y
    rw [le_div_iff₀ b]
    nlinarith only [mul_nonneg a.le (rpow_nonneg a.le α)]
  have d := a.trans_le c
  have e := rpow_le_rpow_of_nonpos a c (sub_nonpos.mpr j.le)
  rw [rpow_sub_one d.ne',rpow_sub_one a.ne',div_le_div_iff₀ d a] at e
  have f : y * (x-x^α) = x^2 := div_mul_cancel₀ _ b.ne'
  refine ⟨c,show x ≤ y - y^α from ?_⟩
  apply le_of_mul_le_mul_right _ a
  nlinarith only [e,f]

theorem backward (j : α < 1) (h : LeftIntervals α) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) + √(n:ℝ) - (n:ℝ)^(α/2) < ramsey n := by
  have v : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨k,r⟩ := eventually_atTop.1 h
  filter_upwards [v.eventually (eventually_ge_atTop k),
    v.eventually (eventually_gt_atTop 1)] with n a b
  change k ≤ √(n:ℝ) at a
  change 1 < √(n:ℝ) at b
  have w := tilt b j
  dsimp only at w
  rw [sq_sqrt (Nat.cast_nonneg _)] at w
  obtain ⟨q,t,d,f⟩ := r _ (a.trans w.1)
  have u := (isPrimePow_nat_iff q).mpr ⟨q,1,t,by decide,pow_one q⟩
  have s : (√(n:ℝ))^α = (n:ℝ)^(α/2) := by
    rw [sqrt_eq_rpow,← rpow_mul (Nat.cast_nonneg _),show (1:ℝ)/2*α = α/2 by ring]
  rw [← s]
  exact lt_of_not_ge fun z => (exclusion u (w.2.trans d) z).2.not_ge f

theorem exponent_21_80 (h : LeftIntervals (21/40)) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) + √(n:ℝ) - (n:ℝ)^((21:ℝ)/80) < ramsey n := by
  rw [show (21:ℝ)/80 = 21/40/2 by norm_num]
  exact backward (by norm_num) h
#print axioms tilt
#print axioms backward
#print axioms exponent_21_80
end Bounds552.Plane
