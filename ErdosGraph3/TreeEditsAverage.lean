import ErdosGraph3.TreeEditsAlter

/-!
# An alteration bound for every sample size

Average over the s-element subsets. Dividing the incidence count
by the number of samples gives a lower bound on the proportion
of marks whenever every unmarked set has size at most t.
-/

noncomputable section
namespace Bounds564.Edits
open Finset Real Filter Profile Bounds86
open scoped Classical

variable {V : Type} [DecidableEq V] {S T U E X Y : Finset V}
  {F G : Finset (Finset V)} {n m s r t k : ℕ} {c d : Finset V → Bool}

lemma incidence (u : F ⊆ S.powersetCard r) (a : r ≤ s) :
    ∑ T ∈ S.powersetCard s, #(inside F T) = #F * (#S-r).choose (s-r) := by
  unfold inside
  simp_rw [card_filter]
  rw [sum_comm]
  have b : ∀ E ∈ F, (∑ T ∈ S.powersetCard s, if E ⊆ T then 1 else 0 : ℕ) =
      (#S-r).choose (s-r) := by
    intro E i
    obtain ⟨j,v⟩ := mem_powersetCard.mp (u i)
    rw [←card_filter,card_filter_powersetCard_subset _ _ _ j (v.le.trans a),v]
  rw [sum_congr rfl b,sum_const,smul_eq_mul]

theorem sample (w : Marks S F t) (u : F ⊆ S.powersetCard r) (p : 0 < r)
    (a : r ≤ s) (b : s ≤ #S) :
    (s-t)*(#S).choose r ≤ #F*s.choose r := by
  have v : ∀ E ∈ F, E.Nonempty :=
    fun E i => card_pos.mp (p.trans_eq (mem_powersetCard.mp (u i)).2.symm)
  have j : ∀ T ∈ S.powersetCard s, s-t ≤ #(inside F T) := by
    intro T i
    obtain ⟨l,h⟩ := mem_powersetCard.mp i
    have g := charged w v l
    omega
  have g := sum_le_sum j
  rw [incidence u a,sum_const,smul_eq_mul,card_powersetCard] at g
  have h := Nat.mul_le_mul_left (s.choose r) g
  apply le_of_mul_le_mul_right _ (Nat.choose_pos (Nat.sub_le_sub_right b r))
  calc
    _ = s.choose r * ((#S).choose s * (s-t)) := by
      rw [mul_assoc,←Nat.choose_mul a]
      ring
    _ ≤ _ := h
    _ = _ := by ring

#print axioms incidence
#print axioms sample
end Bounds564.Edits
