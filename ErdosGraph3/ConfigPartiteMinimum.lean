import ErdosGraph3.ConfigVolumeIntervals

/-!
# Equality in the product bound

At full capacity every part must have at least floor(v/r)
vertices. This follows from strictness of the geometric
majorant below the smaller of its two contact points.
-/

noncomputable section
namespace Bounds1157.Partite
open Finset Filter Bounds1158 Bounds1157.Volume
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n q r s t u v : ℕ} {ε δ C : ℝ}
  {U : Finset V} {χ : V → Fin r} {L : Fin r → Finset V} {g : Fin r → ℕ}

lemma strict (h : d < q) :
    (d:ℝ)*(ratio q)^q < (q:ℝ)*(ratio q)^d := by
  have y := Volume.discrete (by omega : 0 < q) (d+1)
  have z : 0 < ratio q := zero_lt_one.trans_le (one_le_ratio q)
  have p : (d:ℝ)*ratio q < ↑(d+1) := by
    rw [ratio,Nat.cast_add,Nat.cast_one,mul_add,mul_one,mul_one_div]
    exact add_lt_add_right ((div_lt_one (by exact_mod_cast (show 0 < q by omega) : (0:ℝ) < q)).mpr
      (by exact_mod_cast h)) _
  apply lt_of_mul_lt_mul_right _ z.le
  rw [mul_right_comm (d:ℝ),mul_assoc (q:ℝ),← pow_succ]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right p (by positivity)) y

lemma minimum_size (p : 0 < r) (w : 0 < v/r) (g : Fin r → ℕ)
    (b : ∑ i, g i ≤ v) (l : volume r v ≤ ∏ i, g i) (j : Fin r) : v/r ≤ g j := by
  let q := v/r
  have z : 0 < ratio q := zero_lt_one.trans_le (one_le_ratio q)
  have a : 0 < volume r v := by unfold volume; positivity
  have u (i) : 0 < g i := by
    by_contra! e
    have t : ∏ j, g j = 0 := prod_eq_zero (mem_univ i) (by omega)
    omega
  by_contra! h
  have t : ∏ i, ((g i:ℝ)*(ratio q)^q) < ∏ i, ((q:ℝ)*(ratio q)^(g i)) :=
    prod_lt_prod (fun i _ => mul_pos (by exact_mod_cast u i) (by positivity))
      (fun i _ => Volume.discrete w (g i)) ⟨j,mem_univ _,strict h⟩
  simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum] at t
  rw [← pow_mul,mul_comm q r,← Nat.cast_prod] at t
  have k := t.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_ratio q) b)
    (by positivity))
  have y := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l : (volume r v:ℝ) ≤ ↑(∏ i, g i))
    (show 0 ≤ (ratio q)^(r*q) by positivity)
  rw [formula p w] at y
  exact k.not_ge y

#print axioms strict
#print axioms minimum_size
end Bounds1157.Partite
