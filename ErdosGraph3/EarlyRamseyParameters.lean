import ErdosGraph3.EarlyRamseyBinomial

/-!
# A size parameter covering both costs

Multiply the splitting threshold by the tenth power of the
binomial estimate before evaluating the law and weight budgets.
This is enough to cover the terminal obstruction calculation.
-/

noncomputable section
namespace Bounds562.Early
open Finset Bounds86 Real Split
open scoped Classical

variable {s i j n q C N t : ℕ} {L R D H : ℝ} {P : Plan s L}

def scale (j s : ℕ) := 100*2^(j+s)*(2^(j+s))^s*2^((s+3)*2^j)

lemma scale_pos (j s : ℕ) : 0 < scale j s := by unfold scale; positivity

lemma big_product {a B m : ℕ} (l : a ≤ n) (u : 1 ≤ n) (v : 1 ≤ q)
    (e : 1 ≤ B) (j : m ≤ q*B) : price q a m ≤ ((100*n*q*B:ℕ):ℝ) := by
  let Y := n*q*B
  have t : n ≤ n*q := Nat.le_mul_of_pos_right n v
  have w : n ≤ Y := t.trans (Nat.le_mul_of_pos_right _ e)
  have d : q*B ≤ Y := Nat.mul_le_mul_right B (Nat.le_mul_of_pos_left _ u)
  have r : q ≤ Y := (Nat.le_mul_of_pos_right q e).trans d
  have f : 100*n*q*B = 100*Y := by unfold Y; ring
  rw [f]
  unfold price
  exact_mod_cast (show 8+q+m+a ≤ 100*Y by omega)

lemma terminal_limit (j s : ℕ) :
    limit ((2^(j+s))^s) (2^j) (2^(j+s)) ≤ ((scale j s ^ 10 : ℕ) : ℝ) := by
  have v : 1 ≤ (2:ℕ)^(j+s) := one_le_pow₀ (by decide)
  have w := big_product (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show j ≤ j+s by omega)) v (one_le_pow₀ v) (one_le_pow₀ (by decide))
      (graph_length j s ((2^(j+s))^s))
  rw [limit,Nat.cast_pow]
  have a : (1:ℝ) ≤ scale j s := by exact_mod_cast (scale_pos j s : 1 ≤ _)
  exact (pow_le_pow_left₀ (price_pos _ _ _).le w 3).trans (pow_le_pow_right₀ a (by decide))

theorem configure (v : width C ≤ j) :
    Config C s j (2^(j+s)) (scale j s ^ 10) := by
  have x := Nat.lt_two_pow_self (n := j+s)
  have l : 1 ≤ j := (by unfold width; omega : 1 ≤ width C).trans v
  have y : 1 ≤ (2:ℕ)^((s+3)*2^j) := one_le_pow₀ (by decide)
  refine ⟨rfl,l,by omega,by omega,by omega,?_,terminal_limit j s⟩
  exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ y) 10

#print axioms terminal_limit
#print axioms configure
end Bounds562.Early
