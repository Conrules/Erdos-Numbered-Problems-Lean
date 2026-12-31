import ErdosGraph3.PlaneMeanTail

/-!
# Union bounds and averaging over blocks

If each block is missed with probability at most 1/n,
there is a sample leaving at most n missed blocks out
of at most n².
-/

noncomputable section
namespace Bounds1159.Sample
open Finset Filter Real
open scoped Classical

variable {P : Type} [Fintype P] {p t x a b : ℝ}
  {S T U : Finset P} {f g : Finset P → ℝ}

variable {E F G : Finset P → Prop}

theorem pair (u : 0 ≤ p) (v : p ≤ 1) (h : ∀ S, E S → F S ∨ G S) :
    chance p E ≤ chance p F + chance p G := by
  have a (S : Finset P) : flag E S ≤ flag F S + flag G S := by
    by_cases e : E S
    · rw [flag,if_pos e]
      rcases h S e with f|g
      · rw [flag,if_pos f]
        exact le_add_of_nonneg_right (flag_nn _ _)
      rw [show flag G S = 1 by rw [flag,if_pos g]]
      exact le_add_of_nonneg_left (flag_nn _ _)
    rw [flag,if_neg e]
    exact add_nonneg (flag_nn _ _) (flag_nn _ _)
  exact (mono u v a).trans_eq (plus _ _ _)

theorem union_bound {I : Type} (u : 0 ≤ p) (v : p ≤ 1) (B : Finset I)
    (H : I → Finset P → Prop) (h : ∀ S, E S → ∃ i ∈ B, H i S)
    (g : ∀ i ∈ B, chance p (H i) ≤ a) : chance p E ≤ B.card*a := by
  have t (S : Finset P) : flag E S ≤ ∑ i ∈ B, flag (H i) S := by
    by_cases e : E S
    · obtain ⟨i,b,w⟩ := h S e
      have l := single_le_sum (f := fun j => flag (H j) S) (fun _ _ => flag_nn _ _) b
      rw [show flag (H i) S = 1 by rw [flag,if_pos w]] at l
      rw [flag,if_pos e]
      exact l
    rw [flag,if_neg e]
    exact sum_nonneg fun _ _ => flag_nn _ _
  refine (mono u v t).trans ?_
  rw [series _ _ (fun i => flag (H i))]
  exact (sum_le_sum g).trans_eq (by rw [sum_const,nsmul_eq_mul])

theorem aggregate {L : Type} [Fintype L] {n : ℕ} (u : 0 ≤ p) (v : p ≤ 1)
    (F : Finset P → Finset L) (b : Fintype.card L ≤ n^2) (pos : 0 < n)
    (e : ∀ i, chance p (fun S => i ∈ F S) ≤ 1/(n:ℝ)) :
    ∃ S, (F S).card ≤ n := by
  have j : mean p (fun S => ((F S).card:ℝ)) ≤ n := by
    have g (S : Finset P) : ((F S).card:ℝ) = ∑ i, flag (fun T => i ∈ F T) S := by
      trans ∑ i : L, if i ∈ F S then (1:ℝ) else 0
      · rw [← sum_filter]
        simp
      apply sum_congr rfl
      intro i _
      by_cases a : i ∈ F S <;> simp [flag,a]
    simp_rw [g]
    rw [series _ _ (fun i => flag (fun T => i ∈ F T))]
    refine (sum_le_sum (fun i _ => e i)).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,mul_one]
    apply (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr
    rw [←sq]
    exact_mod_cast b
  obtain ⟨S,c⟩ := instance_le u v j
  exact ⟨S,by exact_mod_cast c⟩
#print axioms pair
#print axioms union_bound
#print axioms aggregate
end Bounds1159.Sample
