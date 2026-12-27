import ErdosGraph3.OddWinner
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A uniform charge for the winning coordinate

The average of exp(−uj) over the positive integers up to L
is at most 39/(35uL+13). For uL ≤ 26/35 this is trivial.
Beyond the cutoff a telescoping exponential suffices.
-/

namespace Bounds609.Sharp
open Real Finset Sample

private theorem exp_bound : 4 * exp (9/4) ≤ 39 := by
  have h : exp (9/4) ^ 4 ≤ (2.72:ℝ)^9 := by
    rw [← exp_nat_mul, show (↑(4:ℕ):ℝ)*(9/4) = ↑(9:ℕ)*1 by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
  by_contra! hn
  have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 39/4)
    (show (39:ℝ)/4 ≤ exp (9/4) by linarith) 4
  linarith

private theorem cutoff {x : ℝ} (hx : 26 ≤ 35*x) :
    (35*x+13)*(1-exp (-x)) ≤ 39*x := by
  have h : (13 - 4*x)*exp x ≤ 35*x+13 := by
    have a := mul_le_mul_of_nonneg_right (add_one_le_exp (9/4-x)) (exp_pos x).le
    rw [← exp_add,sub_add_cancel] at a
    linarith [exp_bound]
  rw [exp_neg]
  field_simp
  linarith

theorem sharp_average {L : ℕ} (hL : 0 < L) {u : ℝ} (hu : 0 ≤ u) :
    avg (fun s : Fin L => exp (-(u * den s))) ≤ 39 / (35*(u*L)+13) := by
  rcases le_total (35*(u*L)) 26 with hs|hs
  · apply (avg_exp hL hu).trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_nonneg hu (show 0 ≤ (L:ℝ) by positivity)]
  let f (i : ℕ) := exp (-(u*i))
  have h : u * (∑ s : Fin L, exp (-(u * den s))) ≤ 1 - exp (-(u*L)) := by
    rw [den_sum_eq]
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ range L, (f i - f (i+1)) := by
        refine sum_le_sum fun i _ => ?_
        unfold f
        push_cast
        have a := mul_le_mul_of_nonneg_right (add_one_le_exp u)
          (exp_pos (-(u*((i:ℝ)+1)))).le
        rw [← exp_add,show u + -(u*((i:ℝ)+1)) = -(u*i) by ring] at a
        linarith only [a]
      _ = _ := by rw [sum_range_sub' f L]; simp [f]
  have hp : 0 < u := by
    by_contra! a
    rw [le_antisymm a hu] at hs
    norm_num at hs
  have q := (mul_le_mul_of_nonneg_left h
    (show 0 ≤ 35*(u*L)+13 by positivity)).trans (cutoff hs)
  rw [avg,Fintype.card_fin,div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ hp
  linarith only [q]
where
  den_sum_eq : (∑ s : Fin L, exp (-(u * den s))) =
        ∑ i ∈ range L, exp (-(u * ((i:ℝ)+1))) :=
    Fin.sum_univ_eq_sum_range (fun i => exp (-(u * ((i:ℝ)+1)))) L

#print axioms sharp_average
end Bounds609.Sharp
