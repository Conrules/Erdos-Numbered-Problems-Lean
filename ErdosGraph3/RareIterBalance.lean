import ErdosGraph3.RareIterPack

/-!
# Solving the neighbourhood price inequality

The fifth power of the smaller price is the square of
the partner threshold. The fourth power of the iterated
logarithm appears on squaring the new allowance.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

variable {X r p q β u γ : ℝ} {d e z : ℕ}

def gain (X : ℝ) := log (1 + log X)

lemma gain_nonneg (one : 1 ≤ X) : 0 ≤ gain X :=
  log_nonneg (le_add_of_nonneg_right (log_nonneg one))

lemma gain_mono {Y : ℝ} (one : 1 ≤ X) (a : X ≤ Y) : gain X ≤ gain Y :=
  log_le_log (add_pos_of_pos_of_nonneg one_pos (log_nonneg one))
    (add_le_add le_rfl (log_le_log (one_pos.trans_le one) a))

lemma gain_bound (h : Phase X r q β d) (big : 1024 ≤ log r) :
    gain X ≤ 2*log (log r) := by
  have u : 1 + log X ≤ (log r)^2 := by
    rw [h.size,log_pow]
    norm_num
    nlinarith only [big]
  have a : 0 < 1 + log X := by rw [h.size,log_pow]; norm_num; linarith only [big]
  have b := log_le_log a u
  rw [log_pow] at b
  norm_num at b
  exact b

lemma iter_balance (h : Phase X r q β d) (k : Phase X r u γ e)
    (big : 1024 ≤ log r)
    (mix : (2:ℝ)^256*(d:ℝ)^10*(e:ℝ)^5 ≤ X^6*(log X)^11*(gain X)^4) :
    IterCost X r q γ d := by
  have one : 1 ≤ X := by rw [h.size]; exact one_le_pow₀ h.one
  have a := pow_le_pow_left₀ (gain_nonneg one) (gain_bound h big) 4
  have top : (2:ℝ)^175*(d:ℝ)^10*(e:ℝ)^5 ≤ X^6*(log r)^11*(log (log r))^4 := by
    have s := mix.trans (mul_le_mul_of_nonneg_left a
      (mul_nonneg (pow_nonneg (zero_le_one.trans one) 6) (pow_nonneg (log_nonneg one) 11)))
    rw [show log X = 128*log r by rw [h.size,log_pow]; norm_num] at s
    linarith only [s]
  have v : 65536^2*(d:ℝ)^4*q^6*u^5 ≤ X^6*(log (log r))^4 := by
    apply le_of_mul_le_mul_right _ (pow_pos h.lp 11)
    calc
      _ = 65536^2*(d:ℝ)^4*(q*log r)^6*(u*log r)^5 := by ring
      _ = (2:ℝ)^175*(d:ℝ)^10*(e:ℝ)^5 := by rw [← h.price,← k.price]; ring
      _ ≤ _ := by linarith only [top]
  unfold IterCost
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0)
    (mul_nonneg (pow_pos h.xp 3).le (sq_nonneg _))
  calc
    _ = 65536^2*(d:ℝ)^4*q^6*γ^2 := by ring
    _ = 65536^2*(d:ℝ)^4*q^6*u^5 := by rw [k.square]
    _ ≤ _ := by linarith only [v]

#print axioms gain_nonneg
#print axioms gain_mono
#print axioms gain_bound
#print axioms iter_balance
end Bounds567.Packing.Rare
