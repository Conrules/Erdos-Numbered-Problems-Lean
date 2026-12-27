import ErdosGraph3.OddSharpWinner
import ErdosGraph3.OddCharge

/-!
# A row moment at most 3 exp(1/4+e)

The parameter e covers the total endpoint error. Using a larger
denominator range buys a smaller e but enlarges the parity tail.
-/

namespace Bounds609.Sharp
noncomputable section
open Real Finset Sample
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
  {L : ℕ} {ε : ℝ} (hL : 0 < L) (hl : 7/4 * (Fintype.card V:ℝ) ≤ ε * L)
  {μ : V → ℝ} (hμ : ∀ z, 0 ≤ μ z)

omit [Nonempty V] in
include hL hl hμ in
private theorem winner_product (w : V) (hp : 0 < μ w) (s : Fin L) :
    ∏ z, avg (part μ w s z) ≤
      exp (1/4+ε) / L * exp (-((13*((∑ z, μ z) - μ w)) / (35 * μ w * L) * den s)) := by
  let T := (univ : Finset V).erase w
  let e (z : V) := (7/4 - 13*(μ z * den s / μ w)/35) / L
  have h1 : avg (part μ w s w) = exp (1/4) / L := by
    simp [avg,part]
  have h2 : ∏ z ∈ T, avg (part μ w s z) ≤ ∏ z ∈ T, exp (e z) := by
    refine Finset.prod_le_prod (fun z _ => avg_zero_le (part_nn _ _ _ z)) ?_
    intro z hz
    have hne := (mem_erase.mp hz).1
    have hh : part μ w s z = fun j => factor (μ z * den s / μ w) (den j) := by
      funext j
      simp [part,hne]
    rw [hh,avg,Fintype.card_fin]
    exact mean_factor hL (div_nonneg (mul_nonneg (hμ z) (den_pos _).le) hp.le)
  have h3 : ∑ z ∈ T, e z ≤ ε - (13*((∑ z, μ z) - μ w)) / (35 * μ w * L) * den s := by
    have eq : ∑ z ∈ T, μ z = (∑ z, μ z) - μ w :=
      eq_sub_of_add_eq (sum_erase_add _ _ (mem_univ w))
    have hcr : 7/4 * (T.card:ℝ) ≤ ε*L := by
      exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ T)) (by norm_num)) hl
    simp only [e,← sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul,← mul_sum,eq]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hcr hp.le]
  rw [← mul_prod_erase _ _ (mem_univ w), h1]
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
  rw [← exp_sum]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3) (by positivity)).trans_eq ?_
  rw [show ε - (13*((∑ z, μ z) - μ w)) / (35 * μ w * L) * den s =
      ε + -((13*((∑ z, μ z) - μ w)) / (35 * μ w * L) * den s) by ring, exp_add]
  rw [exp_add]
  ring

omit [Nonempty V] in
include hL hl hμ in
theorem centre_charge (w : V) (hp : 0 < μ w) :
    (∑ s : Fin L, ∏ z, avg (part μ w s z)) ≤
      exp (1/4+ε) * (3 * μ w / ∑ z, μ z) := by
  let B := ∑ z, μ z
  let u := (13*(B - μ w)) / (35 * μ w * L)
  have hb : μ w ≤ B := single_le_sum (fun z _ => hμ z) (mem_univ w)
  have bp : 0 < B := hp.trans_le hb
  have hu : 0 ≤ u := div_nonneg (by linarith) (by positivity)
  refine (sum_le_sum fun s _ => winner_product hL hl hμ w hp s).trans ?_
  rw [← mul_sum,div_mul_eq_mul_div, mul_div_assoc]
  have hu' := sharp_average hL hu
  rw [avg,Fintype.card_fin] at hu'
  refine mul_le_mul_of_nonneg_left (hu'.trans ?_) (exp_pos _).le
  change 39/(35*(u*L)+13) ≤ 3 * μ w / B
  rw [div_le_div_iff₀ (by positivity) bp]
  unfold u
  field_simp
  linarith

include hL hl hμ in
theorem row_moment (h : ∃ z, 0 < μ z) :
    avg (fun ξ : V → Fin L => exp (score μ ξ)) ≤ 3 * exp (1/4+ε) := by
  let F := univ.filter (fun z => 0 < μ z)
  have hp : 0 < ∑ z, μ z := by
    obtain ⟨x,hx⟩ := h
    exact hx.trans_le (single_le_sum (fun z _ => hμ z) (mem_univ x))
  refine (avg_mono (win μ h)).trans ?_
  rw [avg_sum]
  calc
    _ ≤ ∑ w ∈ F, exp (1/4+ε) * (3 * μ w / ∑ z, μ z) := by
      apply sum_le_sum
      intro w hw
      rw [avg_sum]
      have he (s : Fin L) :
          avg (fun ξ : V → Fin L => ∏ z, part μ w s z (ξ z)) =
            ∏ z, avg (part μ w s z) := avg_prod (part μ w s)
      simp_rw [he]
      exact centre_charge hL hl hμ w (mem_filter.mp hw).2
    _ ≤ _ := by
      rw [← mul_sum,← sum_div,← mul_sum,mul_comm 3 (exp _)]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      rw [div_le_iff₀ hp]
      have hh : ∑ z ∈ F, μ z ≤ ∑ z, μ z :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z _ _ => hμ z)
      linarith

#print axioms row_moment
end
end Bounds609.Sharp
