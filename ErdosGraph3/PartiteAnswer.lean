import ErdosGraph3.PartiteUniform

/-!
# Erdős 1158: upper estimate uniform in t

The right-hand side has exactly the exponent in the open
lower-bound question. The factor 1 + r/n^(1/r) does not
depend on the uniformity. Here boxNumber counts unordered
edges, as in the definition of partiteExtremalNumber.
-/

noncomputable section
namespace Bounds1158
open Finset Filter Bounds1157 Bounds1157.Links
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n r s t u v : ℕ} {ε δ C : ℝ}


def target (t r : ℕ) := (t:ℝ) - (r:ℝ)^(1-(t:ℝ))

lemma target_eq (q : 2 ≤ t) (r : ℕ) :
    target t r = (t:ℝ) - ((r:ℝ)^(t-1))⁻¹ := by
  rw [target,show (1:ℝ)-t = -(↑(t-1 : ℕ):ℝ) by
    rw [Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one,neg_sub],
    Real.rpow_neg (by positivity),Real.rpow_natCast]

theorem upper (p : 2 ≤ r) (q : 2 ≤ t) (i : 2^r ≤ n) :
    (t.factorial:ℝ)*boxNumber n t r ≤
      (1 + r/(n:ℝ)^((r:ℝ)⁻¹))*(n:ℝ)^(target t r) := by
  have h : 0 < n := lt_of_lt_of_le (by positivity) i
  have l : 2 ≤ scale n r 1 := by
    apply le_of_pow_le_pow_left₀ (by omega : r ≠ 0) (scale_pos h _ _).le
    rw [root n (by omega : 0 < r)]
    exact_mod_cast i
  rw [target_eq q,← scale_one]
  exact (finite h p q).trans (mul_le_mul_of_nonneg_right
    (add_le_add_right (uniform_error h p l _) _) (by positivity))

theorem uniform_upper (p : 2 ≤ r) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 2 ≤ t →
      (t.factorial:ℝ)*boxNumber n t r ≤ (1+ε)*(n:ℝ)^(target t r) := by
  obtain ⟨N,k⟩ := exists_nat_gt ((r:ℝ)/ε)
  filter_upwards [eventually_ge_atTop (2^r),eventually_ge_atTop (N^r)] with n i j
  have h : 0 < n := lt_of_lt_of_le (by positivity) i
  have l : (N:ℝ) ≤ scale n r 1 := by
    apply le_of_pow_le_pow_left₀ (by omega : r ≠ 0) (scale_pos h _ _).le
    rw [root n (by omega : 0 < r)]
    exact_mod_cast j
  have a : (r:ℝ)/scale n r 1 ≤ ε := by
    rw [div_le_iff₀ (scale_pos h _ _),mul_comm]
    exact (div_le_iff₀ e).mp (k.le.trans l)
  rw [scale_one] at a
  intro t q
  exact (upper p q i).trans (mul_le_mul_of_nonneg_right (add_le_add_right a _) (by positivity))

#print axioms target_eq
#print axioms upper
#print axioms uniform_upper
end Bounds1158
