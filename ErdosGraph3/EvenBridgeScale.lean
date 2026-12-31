import ErdosGraph3.EvenBridgeBudget

/-!
# Certifying rational upper bounds for the costs

If a m ≤ b n then m^(2/3) ≤ x n^(2/3) as soon as
x³ a² ≥ b². The comparisons below use only exact rational
arithmetic and monotonicity.
-/

noncomputable section
namespace Bounds555.Bridge
open Finset SimpleGraph Bounds572
open Function (Injective Embedding)
open scoped Classical

variable {a b k m n p q r s B N : ℕ} {x y z : ℝ}

open Filter Real
open scoped Topology

lemma mass_nn (n : ℕ) : 0 ≤ mass n := by unfold mass; positivity

lemma mass_cube (n : ℕ) : (mass n)^3 = (n:ℝ)^2 := by
  rw [mass,← Real.rpow_mul_natCast (by positivity : 0 ≤ (n:ℝ)),
    show power 2*↑(3:ℕ) = ↑(2:ℕ) by norm_num [power],Real.rpow_natCast]

lemma mass_scale (u : 0 < a) (v : 0 ≤ x) (l : a*m ≤ b*n)
    (e : (b:ℝ)^2 ≤ x^3*(a:ℝ)^2) : mass m ≤ x*mass n := by
  have h : (a:ℝ)*m ≤ (b:ℝ)*n := by exact_mod_cast l
  have g := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow,mul_pow] at g
  apply (pow_le_pow_iff_left₀ (mass_nn m)
    (mul_nonneg v (mass_nn n)) (by decide : (3:ℕ) ≠ 0)).mp
  rw [mass_cube,mul_pow,mass_cube]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (a:ℝ)^2)
  exact g.trans ((mul_le_mul_of_nonneg_right e (sq_nonneg _)).trans_eq (by ring))

lemma mass_half (n : ℕ) : mass (n/2) ≤ (629961/1000000)*mass n :=
  mass_scale (a := 2) (b := 1) (by decide) (by norm_num) (by omega) (by norm_num)

lemma mass_third (n : ℕ) : mass (n/3) ≤ (480750/1000000)*mass n :=
  mass_scale (a := 3) (b := 1) (by decide) (by norm_num) (by omega) (by norm_num)
#print axioms mass_cube
#print axioms mass_scale
#print axioms mass_half
#print axioms mass_third
end Bounds555.Bridge
