import ErdosGraph3.SplitRoleCost

/-!
# A weighted count of low-order comparisons

We retain the individual tag counts, avoiding a separate worst-case
estimate for the number of choices on every subset. This keeps the
extrapolation cost cubic in the total number of tags.
-/

noncomputable section
namespace Bounds562.Role
open Finset SimpleGraph Real
open scoped Classical

variable {I : Type*}

def elementary (a : I → ℝ) (s : Finset I) (d : ℕ) :=
  ∑ u ∈ tests s d, ∏ i ∈ u, a i

theorem elementary_step [DecidableEq I] (a : I → ℝ) {s : Finset I} (d : ℕ)
    {i : I} (h : i ∉ s) :
    elementary a (insert i s) (d+1) =
      elementary a s (d+1) + a i * elementary a s d := by
  unfold elementary tests
  rw [sum_filter,sum_filter,sum_filter,sum_powerset_insert h,mul_sum]
  congr 1
  apply sum_congr rfl
  intro u hu
  have n := notMem_mono (mem_powerset.mp hu) h
  simp only [prod_insert n,card_insert_of_notMem n,add_le_add_iff_right,mul_ite,mul_zero]

theorem elementary_bound {a : I → ℝ} (p : ∀ i, 0 ≤ a i) (s : Finset I) (d : ℕ) :
    elementary a s d ≤ (1 + ∑ i ∈ s, a i)^d := by
  induction s using Finset.induction_on generalizing d with
  | empty => simp [elementary,tests,sum_filter]
  | @insert i s h ih =>
    cases d with
    | zero =>
      have t : tests (insert i s) 0 = {∅} := by ext u; simp [tests]; aesop
      simp [elementary,t]
    | succ d =>
      rw [elementary_step _ d h,sum_insert h]
      refine (add_le_add (ih (d+1)) (mul_le_mul_of_nonneg_left (ih d) (p i))).trans ?_
      let B := ∑ j ∈ s, a j
      have b : 0 ≤ B := sum_nonneg (fun j _ => p j)
      change (1+B)^(d+1) + a i * (1+B)^d ≤ (1+(a i+B))^(d+1)
      rw [pow_succ,pow_succ,show (1+B)^d * (1+B) + a i * (1+B)^d =
          (1+B)^d * (1+(a i+B)) by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith)
        (by linarith [p i]) d) (by linarith [p i])

theorem plus_one (a : I → ℝ) (s : Finset I) :
    ∑ u ∈ s.powerset, ∏ i ∈ u, a i = ∏ i ∈ s, (1 + a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [sum_powerset_insert h,prod_insert h,← ih,add_mul,one_mul,mul_sum]
    congr 1
    exact sum_congr rfl fun u hu => prod_insert (notMem_mono (mem_powerset.mp hu) h)

#print axioms elementary_bound
#print axioms plus_one
end Bounds562.Role
