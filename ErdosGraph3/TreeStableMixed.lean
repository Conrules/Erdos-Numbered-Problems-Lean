import ErdosGraph3.TreeStableTiny

/-!
# Blocking with two kinds of marked edges

Two families, possibly of different uniformities, must together
charge at least t deletions in every sample of size 2t. For t ≥ 2
at least one family therefore contributes one edge on average.
-/

noncomputable section
namespace Bounds564.Edits
open Finset Real Filter Profile Bounds86
open scoped Classical

variable {V : Type} [DecidableEq V] {S T U E X Y : Finset V}
  {F G : Finset (Finset V)} {n m s r t k : ℕ} {c d : Finset V → Bool}

variable {I : Type} {e : V → V → I} {α β δ ε x y : ℝ}

variable {j : ℕ}

lemma mixed (u : F ⊆ T.powersetCard j) (v : G ⊆ T.powersetCard r)
    (p : 0 < j) (q : 0 < r) (b : 2*t ≤ #T) (a : 2 ≤ t)
    (w : Marks T (F ∪ G) t) :
    (#T)^j ≤ #F*(2*t)^j ∨ (#T)^r ≤ #G*(2*t)^r := by
  have l : ∀ E ∈ F ∪ G, E.Nonempty := by
    intro E i
    apply card_pos.mp
    rcases mem_union.mp i with h|h
    · rwa [(mem_powersetCard.mp (u h)).2]
    rwa [(mem_powersetCard.mp (v h)).2]
  have h : ∀ X ∈ T.powersetCard (2*t), 2 ≤ #(inside F X) + #(inside G X) := by
    intro X i
    obtain ⟨y,z⟩ := mem_powersetCard.mp i
    have g := charged w l y
    rw [show inside (F ∪ G) X = inside F X ∪ inside G X by
      unfold inside; rw [filter_union]] at g
    have := card_union_le (inside F X) (inside G X)
    omega
  have z := sum_le_sum h
  rw [sum_const,smul_eq_mul,card_powersetCard,sum_add_distrib] at z
  by_contra! g
  have i := tiny u b g.1
  have j := tiny v b g.2
  omega

lemma dichotomy (u : F ⊆ T.powersetCard j) (v : G ⊆ T.powersetCard r)
    (p : 0 < j) (q : 0 < r) (w : Marks T (F ∪ G) ⌊exp x⌋₊)
    (l : 0 < #T) (a : log 2 ≤ x) (b : 2*x ≤ log #T)
    (d : log 8 + 2*x ≤ ε*log #T) :
    ((#T:ℝ)^(1-ε))^j ≤ #F ∨ ((#T:ℝ)^(1-ε))^r ≤ #G := by
  let t := ⌊exp x⌋₊
  obtain ⟨i,y⟩ := room a b l
  have z : ((2*t:ℕ):ℝ) ≤ (#T:ℝ)^ε := calc
    _ ≤ 2*exp x := by
      push_cast
      exact mul_le_mul_of_nonneg_left (Nat.floor_le (exp_pos _).le) (by norm_num)
    _ = exp (log 2+x) := by rw [exp_add,exp_log (by norm_num)]
    _ ≤ _ := by
      rw [rpow_def_of_pos (by positivity),mul_comm (log _)]
      apply exp_le_exp.mpr
      linarith only [a,d,log_nonneg (by norm_num : (1:ℝ) ≤ 8)]
  have e : ∀ n m : ℕ, (#T)^n ≤ m*(2*t)^n → ((#T:ℝ)^(1-ε))^n ≤ m := by
    intro n m g
    apply le_of_mul_le_mul_right _ (pow_pos (rpow_pos_of_pos (by positivity : (0:ℝ) < #T) ε) n)
    rw [←mul_pow,←rpow_add (by positivity),sub_add_cancel,rpow_one]
    calc
      _ ≤ (m:ℝ)*((2*t:ℕ):ℝ)^n := by exact_mod_cast g
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) z _) (by positivity)
  exact (mixed u v p q y i w).imp (e j #F) (e r #G)

#print axioms mixed
#print axioms dichotomy
end Bounds564.Edits
