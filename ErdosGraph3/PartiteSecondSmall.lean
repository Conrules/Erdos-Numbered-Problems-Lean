import ErdosGraph3.PartiteSecondLarge

/-!
# Starting estimate without a size threshold

For r ≥ 3 and x ≤ 4r² the initial estimate from the earlier
argument costs at most 5r³/x². In the two-column case the
separate quadratic estimate works at every positive order.
-/

noncomputable section
namespace Bounds1158.Second
open Finset Filter Bounds1158.Matrix Bounds714.Second
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k l : ℕ} {x y z a b c d u v w D M A B L : ℝ}

def coefficient (r : ℕ) : ℝ := if r = 2 then 0 else constant r+5*(r:ℝ)^3

lemma coefficient_nonneg (r : ℕ) : 0 ≤ coefficient r := by
  have := constant_nonneg r
  unfold coefficient
  split <;> positivity

def initial (n r : ℕ) := half r / scale n r 1 + coefficient r / (scale n r 1)^2

lemma initial_nonneg (p : 2 ≤ r) (n : ℕ) : 0 ≤ initial n r := by
  have := half_nonneg (by omega : 1 ≤ r)
  have := coefficient_nonneg r
  unfold initial scale
  positivity

lemma small_host (h : 0 < n) (p : 3 ≤ r) (l : scale n r 1 ≤ 4*(r:ℝ)^2) :
    initialError n r ≤ initial n r := by
  let x := scale n r 1
  have z : 0 < x := scale_pos h _ _
  have i : 1 ≤ x :=
    Real.one_le_rpow (by exact_mod_cast h : (1:ℝ) ≤ n) (by positivity)
  have b := pow_le_pow_right₀ i (show 2 ≤ r-1 by omega)
  have u : (↑(r-1 : ℕ):ℝ) ≤ r := Nat.cast_le.mpr (Nat.sub_le ..)
  have v : (↑(r-2 : ℕ):ℝ) ≤ r := Nat.cast_le.mpr (Nat.sub_le ..)
  have t : initialError n r ≤ r/x + r/x^2 :=
    add_le_add (div_le_div_of_nonneg_right u z.le)
      ((div_le_div_of_nonneg_right v (by positivity : 0 ≤ x^(r-1))).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) b))
  have a : (3:ℝ) ≤ r := by exact_mod_cast p
  have q : (r:ℝ) ≤ (r:ℝ)^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ) ≤ r by linarith) (by decide : 1 ≤ 3)
  have j : (r:ℝ)/x+r/x^2 ≤ coefficient r/x^2 := by
    rw [coefficient,if_neg (by omega)]
    field_simp
    change x ≤ 4*(r:ℝ)^2 at l
    linarith only [q,constant_nonneg r,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg r)]
  exact (t.trans j).trans (le_add_of_nonneg_left
    (div_nonneg (half_nonneg (by omega : 1 ≤ r)) z.le))

#print axioms coefficient_nonneg
#print axioms initial_nonneg
#print axioms small_host
end Bounds1158.Second
