import ErdosGraph3.ShadowEnergyGain

/-!
# A gain proportional to the number of fresh columns

The parameter r measures the selection margin.
A selected set S of size at least r|A| gives gain at least
r³|A| per affected column.
-/

noncomputable section
namespace Bounds1178.Energy
open Finset SimpleGraph Bounds810 Filter
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {B : V → V → Finset V}
  {h κ : ℕ} {i x y z : V} {A S T C : Finset V}
  {u v w : V → ℝ} {r ε δ ρ L : ℝ}

lemma gain_arith {H M a b c r K : ℝ} (p : 0 ≤ r) (q : 0 ≤ M) (d : 2 ≤ r*M)
    (u : (K/2 + 2*H^2*r)*M ≤ a) (v : b ≤ K*M^2/2 + 2*H^2*M)
    (w : c ≤ H^2*M) :
    H^2*r^2*M^2 ≤ 2*r*(M*a-b) - r^2*M*c := by
  have t : H^2*r*M^2 ≤ M*a-b := by
    linarith only [mul_le_mul_of_nonneg_left u q,v,
      mul_le_mul_of_nonneg_left d (mul_nonneg (sq_nonneg H) q)]
  linarith only [mul_le_mul_of_nonneg_left t p,
    mul_le_mul_of_nonneg_left w (mul_nonneg (sq_nonneg r) q)]

lemma scale_arith {H M A T r : ℝ} (p : 0 ≤ r) (q : 0 ≤ M) (a : 0 ≤ A) (d : 1 ≤ H)
    (m : r*A ≤ M) (t : T ≤ H*M) : r^3*A*T ≤ H^2*r^2*M^2 := by
  have h : 0 ≤ H := by linarith only [d]
  have u : H ≤ H^2 := by rw [sq]; exact le_mul_of_one_le_left h d
  linarith only [mul_le_mul_of_nonneg_left t (show 0 ≤ r^3*A by positivity),
    mul_le_mul_of_nonneg_left m (show 0 ≤ r^2*H*M by positivity),
    mul_le_mul_of_nonneg_right u (show 0 ≤ r^2*M^2 by positivity)]

lemma System.step_gain (b : System G B h κ) (p : 1 ≤ h) (q : 0 < r)
    (m : ∀ x ∈ S, G.Adj i x)
    (e : ∀ x ∈ S, 2*(h:ℝ)^2*r < load B h κ u i x)
    (a : r*mass A ≤ mass S) (d : 2 ≤ r^2*mass A) :
    r^3*mass A*mass (support B i S) ≤ ∑ x ∈ S, gain G h κ u (times B i S) r x := by
  have t := b.cross_cap p m
  rw [joined_weight] at t
  have w : 2 ≤ r*mass S := by linarith only [d,mul_le_mul_of_nonneg_left a q.le]
  rw [gain_eq]
  refine (scale_arith q.le (mass_nn S) (mass_nn A) (by exact_mod_cast p) a
    (b.support_le i S)).trans ?_
  exact gain_arith q.le (mass_nn S) w (b.load_sum p m e) t (b.square_times i S)

#print axioms gain_arith
#print axioms System.step_gain
end Bounds1178.Energy
