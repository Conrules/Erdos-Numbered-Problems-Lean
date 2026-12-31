import ErdosGraph3.ConfigVolumeRatio

/-!
# The maximum product when q is positive

Multiplication of the geometric majorants leaves only
the sum of the part sizes. The geometric factor for q
is cancelled exactly, so no rounding loss occurs.
-/

noncomputable section
namespace Bounds1157.Volume
open Finset Filter Bounds1158 Bounds1157.Sample
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n q r s t u v : ℕ} {ε δ C : ℝ}


lemma formula (p : 0 < r) (w : 0 < v/r) :
    (volume r v:ℝ)*(ratio (v/r))^(r*(v/r)) = (↑(v/r):ℝ)^r * (ratio (v/r))^v := by
  have j : v%r ≤ r := (Nat.mod_lt v p).le
  have z := Nat.mod_add_div v r
  have b : (ratio (v/r))^v = (ratio (v/r))^(v%r)*(ratio (v/r))^(r*(v/r)) := by
    rw [← pow_add,z]
  rw [b,volume,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,← ratio_identity w,mul_pow,
    ← mul_assoc,← pow_add,Nat.sub_add_cancel j,mul_assoc]

lemma product (p : 0 < r) (w : 0 < v/r) (f : Fin r → ℕ) (b : ∑ i, f i ≤ v) :
    ∏ i, f i ≤ volume r v := by
  let q := v/r
  have j := one_le_ratio q
  have z : 0 < ratio q := zero_lt_one.trans_le j
  have t : ∏ i, ((f i:ℝ)*(ratio q)^q) ≤ ∏ i, ((q:ℝ)*(ratio q)^(f i)) :=
    prod_le_prod (fun _ _ => by positivity) (fun i _ => discrete w (f i))
  simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    prod_pow_eq_pow_sum] at t
  rw [← pow_mul,mul_comm q r] at t
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_prod]
  apply le_of_mul_le_mul_right _ (show 0 < (ratio q)^(r*q) by positivity)
  rw [formula p w]
  exact t.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ j b) (by positivity))

#print axioms formula
#print axioms product
end Bounds1157.Volume
