import ErdosGraph3.SplitRoleChoice

/-!
# Exceptional sets for a finite unnormalized distribution

Products of the copied factors need not be probabilities. The union
estimates below use the actual masses of events.
-/

noncomputable section
namespace Bounds562.Role
open Finset SimpleGraph Real
open scoped Classical

variable {X : Type*} [Fintype X] {μ : X → ℝ} {A B : X → Prop}

def event (μ : X → ℝ) (P : X → Prop) := ∑ x, if P x then μ x else 0

theorem event_nonneg (pn : ∀ x, 0 ≤ μ x) (P : X → Prop) : 0 ≤ event μ P :=
  sum_nonneg fun x _ => by split <;> first | exact pn x | exact le_rfl

theorem event_mono (pn : ∀ x, 0 ≤ μ x) (h : ∀ x, A x → B x) :
    event μ A ≤ event μ B := by
  refine sum_le_sum ?_
  intro x _
  by_cases g : A x
  · simp [g,h x g]
  rw [if_neg g]
  split <;> first | exact pn x | exact le_rfl

theorem event_or (pn : ∀ x, 0 ≤ μ x) (A B : X → Prop) :
    event μ (fun x => A x ∨ B x) ≤ event μ A + event μ B := by
  unfold event
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases g : A x <;> by_cases h : B x <;> simp [g,h,pn x]

theorem event_union {J : Type*} (pn : ∀ x, 0 ≤ μ x) (S : Finset J) (E : J → X → Prop) :
    event μ (fun x => ∃ j ∈ S, E j x) ≤ ∑ j ∈ S, event μ (E j) := by
  unfold event
  rw [sum_comm (s := S)]
  apply sum_le_sum
  intro x _
  have hp (j : J) (_ : j ∈ S) : 0 ≤ if E j x then μ x else 0 := by
    split <;> first | exact pn x | exact le_rfl
  split
  · next h =>
      obtain ⟨j,jh,g⟩ := h
      exact (if_pos g).symm.trans_le (single_le_sum hp jh)
  exact sum_nonneg hp

theorem event_split (μ : X → ℝ) (P : X → Prop) :
    event μ P + event μ (fun x => ¬ P x) = ∑ x, μ x := by
  unfold event
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [h]

#print axioms event_union
#print axioms event_split
end Bounds562.Role
