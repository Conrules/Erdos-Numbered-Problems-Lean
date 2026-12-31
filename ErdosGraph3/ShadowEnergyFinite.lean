import ErdosGraph3.ShadowEnergyDrop
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# An explicit finite threshold independent of the system

One iteration costs only a bounded number of binary
splits at each fixed scale. Repeating until the leading
coefficient reaches 4hr gives a recursive threshold.
-/

noncomputable section
namespace Bounds1178.Energy
open Finset SimpleGraph Bounds810 Filter
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {B : V → V → Finset V}
  {h κ : ℕ} {i x y z : V} {A S T C : Finset V}
  {u v w : V → ℝ} {r ε δ ρ L : ℝ}

def length (δ : ℝ) : ℕ := ⌈δ⁻¹⌉₊

lemma length_le (p : 0 < δ) : 1 ≤ (length δ:ℝ)*δ :=
  (inv_mul_cancel₀ p.ne').symm.le.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) p.le)

def threshold (r : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | j+1, δ => max (2/(r^2*δ)) (threshold r j (δ / 2^(length δ)))

theorem contract (b : System G B h κ) (p : 1 ≤ h) (a : 0 < r)
    (j : ℕ) (d : 0 < δ) (m : 4*(h:ℝ)*r ≤ ρ)
    (t : 1 ≤ ρ + j*r^4) (e : threshold r j δ ≤ order V) :
    Uniform G h κ ρ (δ * (order V)^2) := by
  induction j generalizing ρ δ with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at t
    intro A v
    have c := mul_nonneg (order_nn V) (mass_nn A)
    apply (crude G h κ v A).trans
    linarith only [mul_le_mul_of_nonneg_right t c,mul_nonneg d.le (sq_nonneg (order V))]
  | succ j ih =>
    rw [threshold,max_le_iff] at e
    have g := (div_le_iff₀ (show 0 < r^2*δ by positivity)).mp e.1
    refine Uniform.drop b p a d (length δ) (length_le d) (by linarith only [g]) m ?_
    exact ih (by positivity) (m.trans (le_add_of_nonneg_right (by positivity)))
      (by push_cast at t; linarith only [t]) e.2

theorem finite (b : System G B h κ) (p : 1 ≤ h) (a : 0 < r) (d : 0 < δ)
    (e : threshold r (length (r^4)) δ ≤ order V) :
    Uniform G h κ (4*(h:ℝ)*r) (δ * (order V)^2) :=
  contract b p a _ d le_rfl ((length_le (by positivity)).trans
    (le_add_of_nonneg_left (by positivity))) e

#print axioms length_le
#print axioms contract
#print axioms finite
end Bounds1178.Energy
