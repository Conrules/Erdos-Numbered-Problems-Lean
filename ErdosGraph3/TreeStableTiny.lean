import ErdosGraph3.TreeEditsSeparation

/-!
# When a sample sees less than one edge on average

We use an integer comparison to handle the case where the sample
size is below the uniformity as well as the usual binomial ratio.
-/

noncomputable section
namespace Bounds564.Edits
open Finset Real Filter Profile Bounds86
open scoped Classical

variable {V : Type} [DecidableEq V] {S T U E X Y : Finset V}
  {F G : Finset (Finset V)} {n m s r t k : ℕ} {c d : Finset V → Bool}

variable {I : Type} {e : V → V → I} {α β δ ε x y : ℝ}

variable {j : ℕ}

lemma tiny (u : F ⊆ T.powersetCard r) (b : s ≤ #T) (q : #F*s^r < (#T)^r) :
    ∑ X ∈ T.powersetCard s, #(inside F X) < (#T).choose s := by
  by_cases i : r ≤ s
  · rw [incidence u i]
    have e := Nat.mul_le_mul_left #F (ratio i b)
    have v : #F*(s.choose r) < (#T).choose r := by
      apply lt_of_mul_lt_mul_right (a := (#T)^r) _ (Nat.zero_le _)
      calc
        _ = #F*((#T)^r*s.choose r) := by ring
        _ ≤ _ := e
        _ = (#F*s^r)*(#T).choose r := by ring
        _ < _ := Nat.mul_lt_mul_of_pos_right q (Nat.choose_pos (i.trans b))
        _ = _ := mul_comm _ _
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (s.choose r))
    rw [mul_comm _ ((#T).choose s),Nat.choose_mul i]
    rw [←mul_assoc,mul_comm (s.choose r)]
    exact Nat.mul_lt_mul_of_pos_right v (Nat.choose_pos (Nat.sub_le_sub_right b r))
  have h : ∀ X ∈ T.powersetCard s, inside F X = ∅ := by
    intro X a
    apply eq_empty_iff_forall_notMem.mpr
    intro E y
    obtain ⟨z,w⟩ := mem_filter.mp y
    exact i (((mem_powersetCard.mp (u z)).2.symm.le.trans (card_le_card w)).trans
      (mem_powersetCard.mp a).2.le)
  rw [sum_eq_zero (fun X a => by rw [h X a,card_empty])]
  exact Nat.choose_pos b

#print axioms tiny
end Bounds564.Edits
