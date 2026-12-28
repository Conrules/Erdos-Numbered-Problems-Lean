import ErdosGraph3.CubeLayerLoss

/-!
# A dimension-only budget for the witnesses

At rank r counted from zero we can use at least r/2 witnesses.
We may decline to use witnesses for the first 2D ranks. This
pays at most 2D in extra bias, and caps the coefficient of each
exceptional pair at 1/D when D is positive.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Layer

def size (D r : ℕ) := if r < 2*D then 0 else (r+1)/2

theorem size_le (D r : ℕ) : size D r ≤ (r+1)/2 := by
  unfold size
  split <;> omega

theorem size_ge {D r : ℕ} (u : size D r ≠ 0) : max 1 D ≤ size D r := by
  by_cases a : r < 2*D
  · simp [size,a] at u
  rw [size,if_neg a]
  rw [size,if_neg a] at u
  omega

def budget (D r : ℕ) := 2 * rootLoss r + ind (r < 2*D)

theorem budget_sum (n D : ℕ) :
    (∑ r ∈ range n, budget D r) ≤ 2 * Real.sqrt (2*n-1) + 2*D := by
  have t : (range n).filter (· < 2*D) ⊆ range (2*D) :=
    fun _ h => mem_range.mpr (mem_filter.mp h).2
  have v := card_le_card t
  rw [card_range] at v
  have e (r : ℕ) : ind (r < 2*D) = if r < 2*D then (1 : ℝ) else 0 := by
    by_cases a : r < 2*D <;> simp [ind,a]
  simp only [budget,sum_add_distrib,← mul_sum,rootLoss_sum,e,sum_boole]
  exact add_le_add le_rfl (by exact_mod_cast v)

variable {V : Type*} [LinearOrder V] [Fintype V] {B : Finset V} {r D : ℕ}

theorem spin_budget (p : 0 < r) (h : r ≤ 2*B.card) :
    (uniform V).E (fun x => |totalSpin B x|) ≤ B.card * (2 * rootLoss r) := by
  let t := (uniform V).E (fun x => |totalSpin B x|)
  have ht : t^2 ≤ (B.card : ℝ) := by
    refine ((uniform V).sq _).trans_eq ?_
    simp only [sq_abs]
    simp only [sq,spin_inter,inter_self]
  have v : (r : ℝ) ≤ 2 * B.card := by exact_mod_cast h
  have c : (r : ℝ)*t ≤ B.card * Real.sqrt (2*r) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg (r : ℝ)),
      mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ (r : ℝ)*B.card)]
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (r : ℝ))).mp
  linarith only [c,mul_le_mul_of_nonneg_left (rootLoss_bound p) (Nat.cast_nonneg (α := ℝ) B.card)]

theorem cost_sum {i : V} (hi : i ∉ B) (h : B.card = size D r) :
    (∑ k ∈ range (Fintype.card V+1), (uniform V).E (cost k i B)) ≤ budget D r := by
  rw [total_cost hi]
  by_cases b : B.card = 0
  · rw [show loss B = fun _ => 1 from funext fun _ => if_pos b,(uniform V).const,budget]
    by_cases a : r < 2*D
    · rw [ind,if_pos a]
      linarith [rootLoss_nn r]
    rw [size,if_neg a] at h
    rw [show r = 0 by omega,rootLoss_zero]
    linarith [ind_nn (0 < 2*D)]
  have w : r ≤ 2*B.card := by
    rw [size] at h
    split at h <;> omega
  have t : 0 < r := by
    rw [size] at h
    split at h <;> omega
  apply le_trans _ (le_add_of_nonneg_right (ind_nn _))
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (B.card : ℝ))).mp
  rw [← (uniform V).left]
  refine le_trans (le_of_eq ((uniform V).congr ?_)) (spin_budget t w)
  intro x
  rw [loss,if_neg b,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr b)]

end Layer

#print axioms Layer.budget_sum
#print axioms Layer.cost_sum
end Bounds86
