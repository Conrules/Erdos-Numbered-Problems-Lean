import ErdosGraph3.LocalPropagationSigma

/-!
# Second-order asymptotics at every fixed positive q

The first correction to 1/p is σ(q)/p². The argument uses
two elementary identities and the monotone limit for σ.
-/

noncomputable section
namespace Bounds667.Propagation
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps RamseyGaps.Trace Filter
open Bounds544.Shearer (deg deg_add)
variable {V : Type} {G : SimpleGraph V} {S A T : Finset V}
  {x y : V} {p q k m a n t d r b : ℕ}

open Flags (Dense shrink)
variable {u v z C : ℝ}

open scoped Topology

lemma algebra (a : 1 ≤ p) (e : 1 ≤ q) :
    (p:ℝ) * c p q = (1 - saving q p * (p:ℝ)⁻¹)⁻¹ ∧
    (p:ℝ)^2 * (c p q - 1/(p:ℝ)) = (p:ℝ) * c p q * saving q p := by
  have h : 0 < (p:ℝ) := by exact_mod_cast a
  have t := positive a e
  unfold saving
  constructor
  · symm
    apply inv_eq_of_mul_eq_one_right
    field_simp
    ring
  field_simp

theorem first_order (e : 1 ≤ q) :
    Tendsto (fun p : ℕ => (p:ℝ)*c p q) atTop (𝓝 1) := by
  have l := (converges e).mul (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  rw [mul_zero] at l
  have w := (l.const_sub 1).inv₀ (by norm_num)
  rw [sub_zero,inv_one] at w
  refine w.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with p a
  exact (algebra a e).1.symm

/-- For fixed positive q, c(p,q) = 1/p + σ(q)/p² + o(1/p²). -/
theorem second_order (e : 1 ≤ q) :
    Tendsto (fun p : ℕ => (p:ℝ)^2*(c p q - 1/(p:ℝ))) atTop (𝓝 (sigma q)) := by
  have l := (first_order e).mul (converges e)
  rw [one_mul] at l
  refine l.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with p a
  exact (algebra a e).2.symm

#print axioms algebra
#print axioms first_order
#print axioms second_order
end Bounds667.Propagation
