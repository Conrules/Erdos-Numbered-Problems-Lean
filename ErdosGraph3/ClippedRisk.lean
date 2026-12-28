import ErdosGraph3.ClippedEmbed

/-!
# Sufficient conditions for the entropy step

Separate the three charges and the exponential error. Each receives a
quarter of the allowed drift.
-/

noncomputable section
namespace Bounds567.Packing.Clipped
open Finset SimpleGraph Real
open scoped Classical

variable {n D k M a X r : ℝ} {d t : ℕ}

structure Slack (n D k M a : ℝ) (d : ℕ) : Prop where
  np : 0 < n
  dp : 0 < D
  cap : 1 < M
  slope : 1 ≤ a
  drift : 1024*d*D ≤ n*log M
  contact : 256*d*k*M^2 ≤ n
  variance : 4096*d*a*D^2*M^6 ≤ n^2

lemma Slack.risk (q : Slack n D k M a d) : 16*(d:ℝ)*fee n D k M a ≤ a := by
  have np := q.np
  have dp := q.dp
  have mp := one_pos.trans q.cap
  have lp := log_pos q.cap
  have ap := one_pos.trans_le q.slope
  have a₁ : 16*(d:ℝ)*(jump n D M a)^2 ≤ a/4 := by
    unfold jump
    field_simp
    linarith only [q.variance]
  have a₂ : 16*(d:ℝ)*(a/n*rowTax D M) ≤ a/4 := by
    unfold rowTax
    field_simp
    linarith only [q.drift]
  have a₃ : 16*(d:ℝ)*(a/n*(4*k*M^2)) ≤ a/4 := by
    field_simp
    linarith only [q.contact]
  have a₄ : 16*(d:ℝ)*(a/n*(16*D^2*M^4/n)) ≤ a/4 := by
    have u : M^4 ≤ a*M^6 := (pow_le_pow_right₀ q.cap.le (by decide : 4 ≤ 6)).trans
      (le_mul_of_one_le_left (pow_pos mp 6).le q.slope)
    field_simp
    linarith only [q.variance,mul_le_mul_of_nonneg_left u
      (by positivity : 0 ≤ (d:ℝ)*D^2),sq_nonneg n]
  unfold fee pairTax
  linarith only [a₁,a₂,a₃,a₄]

theorem Slack.margin (q : Slack n D k M a d)
    (step : 8*a*D*M^3 ≤ n) (sites : 4*(t:ℝ)*M ≤ n) (tests : (t:ℝ)*(1+t) ≤ exp (a/8)) :
    Margin n D k M a d t := by
  have dp := q.dp
  have mp := one_pos.trans q.cap
  refine ⟨q.cap,one_pos.trans_le q.slope,?_,?_,sites,q.risk,tests⟩
  · have u : M ≤ a*M^3 := (le_self_pow₀ q.cap.le (by decide : 3 ≠ 0)).trans
      (le_mul_of_one_le_left (pow_pos mp 3).le q.slope)
    linarith only [step,mul_le_mul_of_nonneg_left u dp.le,mul_pos dp mp]
  rw [jump,div_mul_eq_mul_div,div_le_one q.np]
  linarith only [step]

#print axioms Slack.risk
#print axioms Slack.margin
end Bounds567.Packing.Clipped
