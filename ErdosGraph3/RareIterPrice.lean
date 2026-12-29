import ErdosGraph3.RareDualLinear

/-!
# Recovering an iterated logarithm in the sparse case

The previous sparse case embedded the entire core greedily.
Here we aim for 32dD ≤ F log log r and use a second, local
core inside the neighbourhood. F denotes the outer red degree
and D bounds the internal red degree after taking a large subset.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

variable {X r p q β u γ F D M n m t : ℝ} {d e : ℕ}

def reserve (r : ℝ) := √(log r)

def IterCost (X r q γ : ℝ) (d : ℕ) :=
  65536*(d:ℝ)^2*γ*q^3 ≤ X^3*(log (log r))^2

lemma iter_one (big : 1024 ≤ log r) : 1 ≤ log (log r) := by
  have a : (0:ℝ) < 1024 := by norm_num
  have b := log_le_log a big
  rw [show (1024:ℝ) = 2^10 by norm_num,log_pow] at b
  norm_num at b
  have e := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [log_inv] at e
  linarith only [b,e]

lemma reserve_bounds (h : Phase X r q β d) (big : 1024 ≤ log r) :
    1 ≤ reserve r ∧ reserve r ≤ r ∧ log (log r) = 2*log (reserve r) ∧
    log (log r) * reserve r ≤ 2 * log r := by
  have a : 1 ≤ reserve r := one_le_sqrt.mpr (by linarith)
  have b := one_pos.trans_le a
  have e : reserve r ^ 2 = log r := sq_sqrt h.lp.le
  have u : log (log r) = 2 * log (reserve r) := by
    rw [← e,log_pow]
    norm_num
  refine ⟨a,?_,u,?_⟩
  · linarith only [le_self_pow₀ a (by decide : 2 ≠ 0),e,log_le_sub_one_of_pos h.rp]
  rw [u]
  linarith only [e,mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos b) b.le,b]

lemma Phase.inner_degree (h : Phase X r q β d) (lg : X ≤ q*F)
    (short : γ ≤ X) (cap : F*D^2 ≤ 32*γ + 2*F) : D ≤ 6*√q := by
  have fp := pos_of_mul_pos_right (h.xp.trans_le lg) h.qp.le
  have a : 1 ≤ q := (one_le_pow₀ h.one).trans h.qlo
  have v : D^2 ≤ 36*q := by
    apply le_of_mul_le_mul_left _ fp
    linarith only [cap,short,lg,mul_le_mul_of_nonneg_right a fp.le,fp]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  nlinarith only [v,sq_sqrt h.qp.le]

lemma Phase.iter_degree (h : Phase X r q β d) (big : 1024 ≤ log r)
    (cost : IterCost X r q γ d) (lg : X ≤ q*F)
    (cap : F*D^2 ≤ 32*γ + 2*F) : 32*d*D ≤ F * log (log r) := by
  have fp := pos_of_mul_pos_right (h.xp.trans_le lg) h.qp.le
  have f := (h.neighbourhood fp (h.short.trans lg)).2
  have wide : 64*(d:ℝ) ≤ F * log (log r) := by
    linarith only [f,h.upper,h.pow_le (by decide : 53 < 73),pow_pos h.rp 53,
      mul_le_mul_of_nonneg_left (iter_one big) fp.le]
  have u : 65536*(d:ℝ)^2*γ ≤ F^3*(log (log r))^2 := by
    apply le_of_mul_le_mul_right _ (pow_pos h.qp 3)
    unfold IterCost at cost
    linarith only [cost,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.xp.le lg 3)
      (sq_nonneg (log (log r)))]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0)
    (mul_nonneg fp.le (zero_le_one.trans (iter_one big)))
  apply le_of_mul_le_mul_left _ fp
  have e := pow_le_pow_left₀ (show 0 ≤ 64*(d:ℝ) by positivity) wide 2
  linarith only [u,mul_le_mul_of_nonneg_left cap (sq_nonneg (d:ℝ)),
    mul_le_mul_of_nonneg_right e fp.le]

#print axioms iter_one
#print axioms reserve_bounds
#print axioms Phase.inner_degree
#print axioms Phase.iter_degree
end Bounds567.Packing.Rare
