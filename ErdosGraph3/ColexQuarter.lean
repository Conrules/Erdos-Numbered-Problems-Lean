import ErdosGraph3.ColexTrim
import ErdosGraph3.GapTraceDegree
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A quarter-exponent bound on sparse clique packings

When the allowed incidences per test vertex are at most
1/128 of the block size, trim at most a quarter of the
packing. In the large case the closed degree in the
remainder is at most 1/64 of its order.
-/

noncomputable section
namespace Bounds545
open Finset SimpleGraph Real Bounds87 RamseyGaps Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A P : Finset V} {S T B U X Y Q : Finset W} {x y : W}
  {k r f n m t d b a i j z h N : ℕ} {p q ε c : ℝ}

open RamseyGaps.Trace

lemma Packed.quarter (h : Packed C U k d z) (l : 0 < k) (b : 128*d ≤ k)
    (s : 1024*z ≤ #U) :
    ∃ T ⊆ U, #U ≤ 2*#T ∧ ∀ x ∈ T, 64 * #(ball C T x) ≤ #T := by
  obtain ⟨T,t,i,f⟩ := h.trim 4
  refine ⟨T,t,by omega,?_⟩
  intro x e
  apply le_of_mul_le_mul_left _ l
  have v : 3*#U ≤ 4*#T := by omega
  linarith only [f x e,Nat.mul_le_mul_right (#U) b,
    Nat.mul_le_mul_left k s,Nat.mul_le_mul_left k v]

lemma quarter_rate :
    2*(log (1+1/64) - (1/64)*log (1/64)) ≤ 15 * log 2 / 64 := by
  have e : log (1/64) = -6*log 2 := by
    rw [show (1:ℝ)/64 = (2^6)⁻¹ by norm_num,log_inv,log_pow]
    norm_num
  linarith only [e,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1+1/64),
    log_two_gt_d9]

lemma quarter_bound (g : Avoid C T m m) (e : 16*m ≤ 17*n)
    (h : ∀ x ∈ T, 64 * #(ball C T x) ≤ #T) : (#T:ℝ) ≤ 2^((n:ℝ)/4) := by
  rcases T.eq_empty_or_nonempty with a|a
  · rw [a,card_empty,Nat.cast_zero]
    positivity
  have l (x : W) (i : x ∈ T) : (#(ball C T x):ℝ) ≤ 1/64 * #T := by
    have s : 64 * (#(ball C T x):ℝ) ≤ #T := by exact_mod_cast h x i
    linarith only [s]
  have r := log_size g a (by norm_num : (0:ℝ) < 1/64) (by norm_num) (by norm_num) l
  have i : 0 < (#T:ℝ) := Nat.cast_pos.mpr (card_pos.mpr a)
  apply (log_le_log_iff i (by positivity)).mp
  rw [log_rpow (by norm_num)]
  have s : 15 * (m:ℝ) ≤ 16*n := by exact_mod_cast (show 15*m ≤ 16*n by omega)
  linarith only [r,mul_le_mul_of_nonneg_left quarter_rate (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_right s (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

#print axioms Packed.quarter
#print axioms quarter_rate
#print axioms quarter_bound
end Bounds545
