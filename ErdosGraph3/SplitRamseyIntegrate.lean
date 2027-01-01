import ErdosGraph3.SplitRamseyLaw

/-!
# Weighted control of the exceptional event

The extension test uses the independent law before restriction
to a red clique. It can be multiplied by an old weight bounded
by exp a. No lower bound on the probability of the conditioning
event is required.
-/

noncomputable section
namespace Bounds562.Split
open Finset Bounds86 Real
open scoped Classical

variable {V U : Type} [Fintype V] [Fintype U] {σ μ ν : Law V} {ρ : Law U}
  {a b d h r R L : ℝ} {p i n q t : ℕ}

variable {w : V → ℝ} {K : V × U → ℝ} {P : V → Prop} {Q : V × U → Prop}

theorem separate (σ : Law V) (ρ : Law U) (w : V → ℝ) (K : V × U → ℝ) (Q : V × U → Prop) :
    avg (σ.prod ρ) (fun z => w z.1 * K z) Q =
      ∑ x, σ x * w x * avg ρ (fun y => K (x,y)) (fun y => Q (x,y)) := by
  unfold avg
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro y _
  simp only [Law.prod]
  split <;> ring

def bad (ρ : Law U) (b : ℝ) (K : V × U → ℝ) (P : V → Prop) (Q : V × U → Prop)
    (x : V) : Prop :=
  P x ∧ avg ρ (fun y => K (x,y)) (fun y => Q (x,y)) < exp (-b)

theorem integrate (σ : Law V) (ρ : Law U) (v : ∀ x, 0 ≤ w x)
    (z : ∀ x, w x ≤ exp a) (u : ∀ s, 0 ≤ K s) (P : V → Prop) (Q : V × U → Prop)
    (b : ℝ) :
    avg σ w P ≤ exp b * avg (σ.prod ρ) (fun s => w s.1 * K s) Q +
      exp a * pr σ (bad ρ b K P Q) := by
  rw [separate,pr,avg,avg,Finset.mul_sum,Finset.mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro x _
  have l := avg_pos ρ (w := fun y => K (x,y)) (fun _ => u _) (fun y => Q (x,y))
  have t := mul_nonneg (σ.pos x) (v x)
  have h := mul_nonneg (exp_pos b).le (mul_nonneg t l)
  by_cases e : bad ρ b K P Q x
  · rw [if_pos e.1,if_pos e,mul_one,mul_comm (exp a)]
    exact le_add_of_nonneg_of_le h (mul_le_mul_of_nonneg_left (z x) (σ.pos x))
  rw [if_neg e,mul_zero,add_zero]
  split
  · rename_i j
    have i := le_of_not_gt (fun f => e ⟨j,f⟩)
    have g := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left i t) (exp_pos b).le
    simpa only [mul_left_comm (exp b) (σ x * w x),←exp_add,add_neg_cancel,exp_zero,mul_one] using g
  exact h

theorem cost (v : ∀ x, 0 ≤ w x) (z : ∀ x, w x ≤ exp a) (u : ∀ s, 0 ≤ K s)
    (parent : avg (σ.prod ρ) (fun s => w s.1 * K s) Q ≤ exp (-r))
    (ex : pr σ (bad ρ b K P Q) ≤ exp (-h))
    (i : d + b + log 2 ≤ r) (j : d + a + log 2 ≤ h) :
    avg σ w P ≤ exp (-d) := by
  refine (integrate σ ρ v z u P Q b).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left parent (exp_pos _).le)
    (mul_le_mul_of_nonneg_left ex (exp_pos _).le)).trans ?_
  rw [←exp_add,←exp_add]
  have x : exp (b + -r) ≤ exp (-d-log 2) := exp_le_exp.mpr (by linarith only [i])
  have y : exp (a + -h) ≤ exp (-d-log 2) := exp_le_exp.mpr (by linarith only [j])
  refine (add_le_add x y).trans ?_
  rw [exp_sub,exp_log (by norm_num)]
  linarith only

#print axioms separate
#print axioms integrate
#print axioms cost
end Bounds562.Split
