import ErdosGraph3.OddWinner

/-!
# From the discounted moment to a norm ratio

Use the sum of both parity masses in the sampling rule. Each true
coordinate loses at most 1/50 of the maximum mass by cancellation.
The loss in the sum of squares is measured against the total mass,
so there is no factor of |V| in the error.
-/

namespace Bounds609.Sample
open Finset

private theorem ratio_algebra {h y q : ℝ} (hh : 49/50 ≤ h) (hy : h^2 ≤ y)
    (hq : q ≤ h^2 + y/25) :
    (49/50)^2 * y ≤ h * (y - q/2 + 1/2) := by
  have hp : 0 ≤ h := by linarith
  have a := mul_le_mul_of_nonneg_left hq hp
  have b := mul_le_mul_of_nonneg_left hy (show 0 ≤ h - 49/50 by linarith)
  have c : 0 ≤ (12/25)*h^2 - (49/50)^2*h + 1/2 := by
    nlinarith [sq_nonneg (2400*h-2401)]
  linarith only [a,b,mul_nonneg hp c]

variable {V : Type*} [Fintype V]

theorem normalized_ratio (a b : V → ℝ) (h : ℝ)
    (h0 : 0 ≤ h) (hs : h^2 = ∑ z, b z ^ 2)
    (hmax : ∃ w, a w = 1)
    (hb : ∀ z, 0 ≤ b z ∧ b z ≤ a z ∧ a z ≤ 1 ∧ a z ≤ b z + 1/50) :
    0 < h ∧ (49/50)^2 * (∑ z, a z) ≤
      h * (4/3 * (∑ z, reward (a z)) + 1/2) := by
  obtain ⟨w,hw⟩ := hmax
  have hh : 49/50 ≤ h := by
    have hle : b w ^ 2 ≤ h ^ 2 := by
      rw [hs]
      exact single_le_sum (fun z _ => sq_nonneg (b z)) (mem_univ w)
    have hw' := (hb w).2.2.2
    nlinarith
  have hy : h^2 ≤ ∑ z, a z := by
    rw [hs]
    apply sum_le_sum
    intro z _
    obtain ⟨v,u,t,_⟩ := hb z
    nlinarith
  have hq : (∑ z, a z ^ 2) ≤ h^2 + (∑ z, a z)/25 := by
    rw [hs, sum_div, ← sum_add_distrib]
    apply sum_le_sum
    intro z _
    obtain ⟨v,u,_,d⟩ := hb z
    nlinarith [mul_le_mul_of_nonneg_right d (show 0 ≤ a z + b z by linarith)]
  refine ⟨by linarith, ?_⟩
  refine (ratio_algebra hh hy hq).trans_eq ?_
  simp only [reward, ← sum_div, ← sum_mul, sum_sub_distrib, ← mul_sum]
  ring

theorem mass_ratio {a b : V → ℝ} {n M : ℝ} (mn : 0 < M)
    (hn : 0 ≤ n) (ns : n^2 = ∑ z, b z ^ 2)
    (peak : ∃ w, a w = M)
    (hb : ∀ z, |b z| ≤ a z ∧ a z ≤ M ∧ a z ≤ |b z| + M/50) :
    0 < n ∧ (49/50)^2 * ((∑ z, a z) / n) ≤
      4/3 * (∑ z, reward (a z / M)) + 1/2 := by
  have hs : (n/M)^2 = ∑ z, (|b z|/M)^2 := by
    simp_rw [div_pow,sq_abs,ns,← sum_div]
  obtain ⟨w,hw⟩ := peak
  have h : ∀ z, 0 ≤ |b z| / M ∧ |b z| / M ≤ a z / M ∧ a z / M ≤ 1 ∧
      a z / M ≤ |b z| / M + 1/50 := by
    intro z
    obtain ⟨h1,h2,h3⟩ := hb z
    refine ⟨by positivity, div_le_div_of_nonneg_right h1 mn.le, (div_le_one mn).mpr h2, ?_⟩
    field_simp
    linarith
  obtain ⟨hp,ht⟩ := normalized_ratio _ _ _ (div_nonneg hn mn.le) hs
    ⟨w,by rw [hw,div_self mn.ne']⟩ h
  have hp' : 0 < n := by rw [lt_div_iff₀ mn] at hp; simpa using hp
  refine ⟨hp', ?_⟩
  rw [← sum_div] at ht
  field_simp at ht ⊢
  linarith only [ht]

#print axioms mass_ratio
end Bounds609.Sample
