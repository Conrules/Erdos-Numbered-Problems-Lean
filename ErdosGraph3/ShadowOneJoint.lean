import ErdosGraph3.ShadowOneScale

/-!
# Erdős 1178: leading constant one half for two large parameters

The same threshold works for k and r, with no condition
relating them. The order threshold can depend on both.
The assertion is an upper bound only.
-/

noncomputable section
namespace Bounds1178.Single
open Finset Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Trim Bounds1178.Angles
open scoped Classical

variable {V : Type} {H B S E F D : Finset (Finset V)} {h k κ n r : ℕ}
  {e f g j : Finset V} {i x y z u v : V} {ε δ : ℝ}
  {T R : Finset V → Finset V}

theorem joint (u : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ r ≥ N,
      ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), AvoidsK r k H →
        (r:ℝ)^4 * #H ≤ ((k:ℝ)-3)*(1/2+ε)*(n:ℝ)^2 := by
  obtain ⟨M,l⟩ := exists_nat_gt (77/(ε/3))
  have t (j : ℕ) (p : M+4 ≤ j) : (77:ℝ)/((j:ℝ)-1) ≤ ε/3 := by
    have m : (M:ℝ)+4 ≤ j := by exact_mod_cast p
    have q := (div_lt_iff₀ (by positivity : 0 < ε/3)).mp l
    rw [div_le_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) M] : 0 < (j:ℝ)-1)]
    linarith only [q,mul_le_mul_of_nonneg_right m u.le,u]
  refine ⟨M+4,?_⟩
  intro k i r j
  have b : 0 < (k:ℝ)-3 := sub_pos.mpr (by exact_mod_cast (show 3 < k by omega))
  have a : (3:ℝ)/((k:ℝ)-1) ≤ ε/3 :=
    (div_le_div_of_nonneg_right (by norm_num : (3:ℝ) ≤ 77) (by linarith)).trans (t k i)
  have d : 1/2+3/((k:ℝ)-1)+77/((r:ℝ)-1) ≤ 1/2+ε-ε/3 := by
    linarith only [a,t r j]
  filter_upwards [scaled (by omega : 4 ≤ k) (by omega : 4 ≤ r)
    (by positivity : 0 < ((k:ℝ)-3)*(ε/3))] with n w
  intro H h
  refine (w H h).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left d b.le]

#print axioms joint
end Bounds1178.Single
