import ErdosGraph3.ShadowCliqueThreshold
import Mathlib.Tactic.FieldSimp

/-!
# A four-edge coefficient of order r⁻⁴

After division by r(r−1) this gives (3r−5)/(2r²(r−1)²(r−2)).
The cost of enforcing linearity is absorbed in the error.
The new coefficient is strictly smaller than 1/(2r(r−1)(r−2))
for every r ≥ 3.
-/

noncomputable section
namespace Bounds1178.Cliques
open Finset SimpleGraph Bounds810 Filter Bounds1178.Blocks Bounds1178.Rows
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {H : Finset (Finset V)} {e f : Finset V} {h n : ℕ} {i x y : V}
  {W : V → V → ℝ} {s b δ ε : ℝ}

def factor (h : ℕ) : ℝ := threshold h / volume h

lemma factor_eq (t : 1 ≤ h) :
    factor h = (3*(h:ℝ)+1) / (2*((h:ℝ)+2)^2*(h+1)^2*h) := by
  have p : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h from t)
  unfold factor threshold side Energy.rate volume
  rw [Nat.cast_one]
  field_simp
  ring

lemma factor_one (h : ℕ) : volume h * factor h = threshold h :=
  mul_div_cancel₀ _ (volume_pos h).ne'

lemma better (t : 1 ≤ h) : factor h < coefficient h := by
  have p : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h from t)
  rw [factor_eq t,coefficient,div_lt_div_iff₀ (by positivity) (by positivity)]
  have a : 0 < 2*((h:ℝ)+2)*(h+1)*h*((h:ℝ)^2+1) := by positivity
  linarith only [a]

theorem density (t : 1 ≤ h) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)),
      Free H h → (#H:ℝ) ≤ (factor h + ε)*(n:ℝ)^2 := by
  have p : threshold h < volume h * (factor h + ε/2) := by
    rw [mul_add,factor_one]
    exact lt_add_of_pos_right _ (mul_pos (volume_pos h) (by positivity))
  have q : 0 < ε/2 := by positivity
  obtain ⟨N,l⟩ := exists_nat_gt (1 / (ε/2))
  filter_upwards [shadow t p,eventually_ge_atTop N] with n u m
  intro H a
  obtain ⟨F,s,k,d⟩ := remove_cost a
  rw [Fintype.card_fin] at d
  have w := u F (a.mono s) k
  rw [total_eq,weight_eq (a.mono s).shape k,mul_assoc (volume h)] at w
  have v := (mul_lt_mul_iff_right₀ (volume_pos h)).mp w
  have g := (div_le_iff₀ q).mp (l.le.trans (Nat.cast_le.mpr m))
  linarith only [d,v,mul_le_mul_of_nonneg_right g (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

#print axioms factor_eq
#print axioms better
#print axioms density
end Bounds1178.Cliques
