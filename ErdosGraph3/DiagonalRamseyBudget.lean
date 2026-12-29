import ErdosGraph3.DiagonalRamseyPart

/-!
# The two ranges of the degree parameter

With N=r^120, use p=r^48 once r≥3/2. On the remaining
range log r≤1/2, so p=r^48/32 suffices in the direct
greedy embedding lemma.
-/

noncomputable section
namespace Bounds567.Diagonal
open Finset SimpleGraph Real Bounds567.Packing Bounds766.Join
open Bounds766.Squares
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {N d : ℕ} {r p : ℝ}

lemma small_budget (h : ¬cone 2 0 ⊑ G) (one : 1 ≤ r)
    (eq : Fintype.card V = N) (sz : (N:ℝ) = r^120) :
    (r^48/32)*(∑ x, (deg G univ x:ℝ)) ≤ 2*N*N := by
  have e := average h one (by rwa [eq])
  have b := pow_le_pow_right₀ one (by decide : 176 ≤ 192)
  have z : 0 ≤ r := by linarith
  rw [sz]
  linarith only [mul_le_mul_of_nonneg_left e (pow_nonneg z 48),
    mul_le_mul_of_nonneg_left b (pow_nonneg z 48),pow_nonneg z 240]

lemma large_budget (h : ¬cone 2 0 ⊑ G) (g : 3/2 ≤ r)
    (eq : Fintype.card V = N) (sz : (N:ℝ) = r^120) :
    r^48*(∑ x, (deg G univ x:ℝ)) ≤ 2*N*N := by
  have e := average h (by linarith : 1 ≤ r) (by rwa [eq])
  have a : 100 ≤ r^16 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) g 16)
  have z : 0 ≤ r := by linarith
  rw [sz]
  linarith only [mul_le_mul_of_nonneg_left e (pow_nonneg z 48),
    mul_le_mul_of_nonneg_left a (pow_nonneg z 224),pow_nonneg z 240]

lemma small_degree (one : 1 ≤ r) (le : r ≤ 3/2) (sz : (N:ℝ) = r^120)
    (q : 30720*(d:ℝ) ≤ r^48 * log N) : 16*(d:ℝ) ≤ r^48/32 := by
  have z : 0 < r := by linarith
  rw [sz,log_pow] at q
  norm_num at q
  have a : log r ≤ 1/2 := by linarith [log_le_sub_one_of_pos z]
  linarith only [q,mul_le_mul_of_nonneg_left a (pow_nonneg z.le 48)]

lemma above (large : 65536 ≤ r) (h : (N:ℝ) = r^120) :
    r^40 ≤ (N:ℝ)^((2:ℝ)/5) ∧ (N:ℝ)^((2:ℝ)/5) ≤ r^48 := by
  have z : 1 ≤ r := by linarith
  have e : (N:ℝ)^((2:ℝ)/5) = r^48 := by
    rw [h,← Real.rpow_natCast_mul (by linarith : 0 ≤ r)]
    norm_num
  rw [e]
  exact ⟨pow_le_pow_right₀ z (by decide),le_rfl⟩

#print axioms small_budget
#print axioms large_budget
#print axioms small_degree
#print axioms above
end Bounds567.Diagonal
