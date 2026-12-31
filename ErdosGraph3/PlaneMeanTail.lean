import ErdosGraph3.PlaneMeanMoment

/-!
# An exponential tail bound with prescribed points

Allow any event that forces T to be sampled and gives
a lower bound on t times the number of sampled points
in the disjoint set U.
-/

noncomputable section
namespace Bounds1159.Sample
open Finset Filter Real
open scoped Classical

variable {P : Type} [Fintype P] {p t x a b : ℝ}
  {S T U : Finset P} {f g : Finset P → ℝ}

def flag (E : Finset P → Prop) (S : Finset P) : ℝ := if E S then 1 else 0
def chance (p : ℝ) (E : Finset P → Prop) := mean p (flag E)

omit [Fintype P] in
lemma flag_nn (E : Finset P → Prop) (S : Finset P) : 0 ≤ flag E S := by
  unfold flag
  split <;> norm_num

lemma moment_bound (u : 0 ≤ p) (v : p ≤ 1) (h : Disjoint T U) (t : ℝ) :
    mean p (tested T U t) ≤ p^T.card*exp ((U.card:ℝ)*p*(exp t-1)) := by
  have l : 0 ≤ 1+p*(exp t-1) := by nlinarith [mul_nonneg u (exp_pos t).le]
  rw [exponential h, mul_assoc (U.card:ℝ),exp_nat_mul]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ l (by rw [add_comm];exact add_one_le_exp _) _) (by positivity)

theorem tail {E : Finset P → Prop} (u : 0 ≤ p) (v : p ≤ 1) (h : Disjoint T U)
    (w : ∀ S, E S → T ⊆ S ∧ x ≤ t*((U ∩ S).card:ℝ)) :
    chance p E ≤ p^T.card * exp ((U.card:ℝ)*p*(exp t-1)-x) := by
  have g (S : Finset P) : flag E S ≤ exp (-x)*tested T U t S := by
    by_cases e : E S
    · obtain ⟨l,b⟩ := w S e
      rw [flag,if_pos e,tested,if_pos l,← exp_add]
      exact one_le_exp_iff.mpr (by linarith)
    rw [flag,if_neg e,tested]
    split <;> positivity
  refine (mono u v g).trans ?_
  rw [factor,sub_eq_add_neg _ x,exp_add]
  refine (mul_le_mul_of_nonneg_left (moment_bound u v h t) (exp_pos _).le).trans_eq ?_
  ring
#print axioms moment_bound
#print axioms tail
end Bounds1159.Sample
