import ErdosGraph3.SplitScreenTest

/-!
# All ordered pairs in a heterogeneous product

Test the second endpoint with its own law. Ordered pairs
include both orientations, so no separate factor two will
be needed. Only distinct positions are required.
-/

noncomputable section
namespace Bounds562.Star.Screen
open Finset Real Split
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]
  {μ ρ ξ ζ : Law X} {ν τ : Law Y} {F G : X → Y → ℝ}
  {a b c r R L H M δ η ε e : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I] {i j : I} {A : I → Law X}

lemma two_points (A : I → Law X) (h : i ≠ j) (P : X → X → Prop) :
    pr (productLaw A) (fun x => P (x i) (x j)) = pr ((A i).prod (A j))
      (fun s => P s.1 s.2) := by
  rw [event,event,Graph.single A j,split]
  simp only [Function.update_self,Function.update_of_ne h]
  exact Graph.marginal A i (fun x => mean (A j) (fun y => ind (P x y)))

def two_bad (P : X → X → Prop) (i j : I) (x : I → X) := i ≠ j ∧ P (x i) (x j)

def some_bad (I : Type) (P : X → X → Prop) (x : I → X) := ∃ i j : I, two_bad P i j x

omit [DecidableEq I] in
lemma many {U : Type} [Fintype U] (D : Law U) (Q : I → I → U → Prop)
    (h : ∀ i j, pr D (Q i j) ≤ e) :
    pr D (fun x => ∃ i j, Q i j x) ≤ (Fintype.card I:ℝ)^2*e := by
  have w : ∀ x, ind (∃ i j, Q i j x) ≤ ∑ i, ∑ j, ind (Q i j x) := by
    intro x
    have t := fun i => sum_nonneg (s := univ) fun j _ => ind_pos (Q i j x)
    by_cases k : ∃ i j, Q i j x
    · obtain ⟨i,j,p⟩ := k
      refine le_trans (ind_le _) ?_
      rw [←show ind (Q i j x) = 1 from if_pos p]
      exact (single_le_sum (fun y _ => ind_pos (Q i y x)) (mem_univ j)).trans
        (single_le_sum (fun i _ => t i) (mem_univ i))
    rw [show ind (∃ i j, Q i j x) = 0 from if_neg k]
    exact sum_nonneg fun i _ => t i
  rw [event]
  apply (mean_mono D w).trans
  simp only [sum_mean,←event]
  exact le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j)
    (le_of_eq (by simp [sq,mul_assoc]))

theorem all_pairs {P : X → X → Prop} (A : I → Law X) (u : 0 ≤ e)
    (h : ∀ i j, i ≠ j → pr ((A i).prod (A j)) (fun s => P s.1 s.2) ≤ e) :
    pr (productLaw A) (some_bad I P) ≤ (Fintype.card I:ℝ)^2*e := by
  apply many _ (two_bad P)
  intro i j
  by_cases a : i = j
  · rw [pr,avg_never _ _ (fun _ t => t.1 a)]
    exact u
  refine le_trans (avg_mono _ (fun _ => zero_le_one) ?_)
    ((two_points A a P).le.trans (h i j a))
  exact fun _ t => t.2

#print axioms two_points
#print axioms many
#print axioms all_pairs
end Bounds562.Star.Screen
