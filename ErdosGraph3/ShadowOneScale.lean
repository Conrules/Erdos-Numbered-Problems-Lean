import ErdosGraph3.ShadowOneTransfer

/-!
# An estimate uniform in the relative sizes of k and r

Up to the error tending to zero with n, the upper bound
on r⁴|H|/((k−3)n²) is 1/2+3/(k−1)+77/(r−1). The
constant in the last summand is not optimized.
-/

noncomputable section
namespace Bounds1178.Single
open Finset Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Trim Bounds1178.Angles
open scoped Classical

variable {V : Type} {H B S E F D : Finset (Finset V)} {h k κ n r : ℕ}
  {e f g j : Finset V} {i x y z u v : V} {ε δ : ℝ}
  {T R : Finset V → Finset V}

theorem scale (p : 4 ≤ k) (q : 4 ≤ r) :
    (r:ℝ)^4 * Angles.density (↑(r-1 : ℕ)) k ≤
      asymptotic k + ((k:ℝ)-3) * (77/↑(r-1 : ℕ)) := by
  have a := Trim.shift (s := ↑(r-1 : ℕ)) (t := 1)
    (by exact_mod_cast (show 3 ≤ r-1 by omega)) (by norm_num)
    (by exact_mod_cast (show 1 ≤ r-1 by omega))
  have m : (↑(r-1 : ℕ):ℝ)+1 = r := by exact_mod_cast (show r-1+1=r by omega)
  rw [m,show (9:ℝ)+68*1=77 by norm_num] at a
  have y : 0 ≤ (k:ℝ)-3 := sub_nonneg.mpr (by exact_mod_cast (show 3 ≤ k by omega))
  have t := saving (Nat.sub_le r 1) (by omega) p
  unfold asymptotic
  linarith only [t,mul_le_mul_of_nonneg_left a y]

theorem scaled (p : 4 ≤ k) (q : 4 ≤ r) (u : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), AvoidsK r k H →
      (r:ℝ)^4 * #H ≤ (((k:ℝ)-3)*(1/2+3/((k:ℝ)-1)+77/((r:ℝ)-1))
        + ε)*(n:ℝ)^2 := by
  have i : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have y := scale p q
  rw [asymptotic,ratio,Nat.cast_sub (by omega : 3 ≤ k),Nat.cast_ofNat,
    show (k:ℝ)-3+2 = (k:ℝ)-1 by ring,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one] at y
  filter_upwards [all_uniformities p q (by positivity : 0 < ε/(r:ℝ)^4)] with n w
  intro H b
  refine (mul_le_mul_of_nonneg_left (w H b) (by positivity : 0 ≤ (r:ℝ)^4)).trans ?_
  rw [← mul_assoc,mul_add,mul_div_cancel₀ _ (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine (add_le_add y (le_refl ε)).trans (le_of_eq ?_)
  ring

#print axioms scale
#print axioms scaled
end Bounds1178.Single
