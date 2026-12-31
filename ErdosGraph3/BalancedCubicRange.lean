import ErdosGraph3.BalancedCubicLower

/-!
# A range for the second coefficient

Subtract the known leading term and divide by n^(4/3).
The resulting sequence has limsup in [1/3,1/2]. The two
inequalities use different quantifiers on the order.
-/

noncomputable section
namespace Bounds714.Cubic
open Finset Filter Bounds1158.Matrix Real
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k q : ℕ} {x y z a b c d : ℝ}

open Bounds1158 Bounds714.Norm

def correction (n : ℕ) := ((exPair n 3:ℝ) - (n:ℝ)^((5:ℝ)/3)/2) / (n:ℝ)^((4:ℝ)/3)

theorem infinitely_often :
    ∃ᶠ n : ℕ in atTop, lower_value n (1/3) (28/81) ≤ 2*(exPair n 3:ℝ) := by
  apply frequently_atTop.mpr
  intro k
  obtain ⟨q,t,h⟩ := Nat.exists_infinite_primes (k+1)
  have w : IsPrimePow q := (isPrimePow_nat_iff q).mpr ⟨q,1,h,by decide,pow_one q⟩
  exact ⟨full_order q,by unfold full_order; omega,lower_projective w⟩

theorem correction_lower (u : c < 1/3) : ∃ᶠ n in atTop, c ≤ correction n := by
  have g : Tendsto (fun n : ℕ => scale n 3 1) atTop atTop := by
    simp only [scale_one]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < (↑(3:ℕ):ℝ)⁻¹)).comp
      tendsto_natCast_atTop_atTop
  have f := (g.const_mul_atTop (sub_pos.mpr u)).eventually (eventually_ge_atTop 1)
  refine (infinitely_often.and_eventually (f.and (eventually_gt_atTop (0:ℕ)))).mono ?_
  rintro n ⟨b,t,z⟩
  let x := scale n 3 1
  have p : 0 < x := scale_pos z _ _
  change 1 ≤ (1/3-c)*x at t
  rw [lower_eq _ _ _ (rfl : x = _)] at b
  have i : (n:ℝ)^((5:ℝ)/3) = x^5 := by simpa using (power n 5).symm
  have j : (n:ℝ)^((4:ℝ)/3) = x^4 := by simpa using (power n 4).symm
  rw [correction,i,j,le_div_iff₀ (by positivity)]
  linarith only [b,mul_le_mul_of_nonneg_right t (show 0 ≤ x^3 by positivity),
    sq_nonneg x,show 0 ≤ x^3 by positivity]

theorem correction_upper : ∀ᶠ n : ℕ in atTop, correction n ≤ 1/2 := by
  filter_upwards [eventually_ge_atTop (1728 : ℕ)] with n i
  let x := scale n 3 1
  have p : 12 ≤ x := root_ge i
  have h : 0 < x := by linarith
  have e : (n:ℝ)^((5:ℝ)/3) = x^5 := by simpa using (power n 5).symm
  have j : (n:ℝ)^((4:ℝ)/3) = x^4 := by simpa using (power n 4).symm
  rw [correction,e,j,div_le_iff₀ (by positivity)]
  have z := graph i
  change 2*(exPair n 3:ℝ) ≤ ceiling x at z
  rw [ceiling] at z
  linarith only [z,mul_nonneg (sub_nonneg.mpr p) (sq_nonneg x),sq_nonneg x]

theorem second_coefficient :
    1/3 ≤ limsup correction atTop ∧ limsup correction atTop ≤ 1/2 := by
  constructor
  · exact le_of_forall_lt_imp_le_of_dense fun _ i =>
      le_limsup_of_frequently_le (correction_lower i) ⟨1/2,correction_upper⟩
  · apply limsup_le_of_le _ correction_upper
    refine ⟨0,fun b hb => ?_⟩
    obtain ⟨n,i,j⟩ := ((correction_lower (by norm_num : (0:ℝ) < 1/3)).and_eventually
      (show ∀ᶠ n in atTop, correction n ≤ b from hb)).exists
    exact i.trans j

#print axioms infinitely_often
#print axioms correction_lower
#print axioms correction_upper
#print axioms second_coefficient
end Bounds714.Cubic
