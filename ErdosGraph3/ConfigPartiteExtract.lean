import ErdosGraph3.ConfigPartiteColours

/-!
# The standard partite extraction factor

Count pairs of a colouring and a retained edge in two orders.
An upper bound b valid for every retained family gives an
upper bound r^r b/r! on the original family.
-/

noncomputable section
namespace Bounds1157.Partite
open Finset Filter Bounds1158 Bounds1157.Volume
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n q r s t u v : ℕ} {ε δ C : ℝ}
  {U : Finset V} {χ : V → Fin r} {L : Fin r → Finset V} {g : Fin r → ℕ}

variable [Fintype V]

lemma weighted (w : Uniform H r) (h : ∀ χ : V → Fin r, #(rainbow χ H) ≤ b) :
    #H*(r.factorial*r^(Fintype.card V-r)) ≤ r^(Fintype.card V)*b := by
  have i := sum_le_sum (s := H) (fun e m => count (w m))
  have j := sum_le_sum (s := univ) (fun χ _ => h χ)
  have e : ∑ a ∈ H, #(univ.filter (fun χ : V → Fin r => hits χ a)) =
      ∑ χ : V → Fin r, #(rainbow χ H) :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun a (χ : V → Fin r) => hits χ a)
  rw [e,sum_const,smul_eq_mul] at i
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,smul_eq_mul] at j
  exact i.trans j

theorem extraction (p : 0 < r) (w : Uniform H r)
    (h : ∀ χ : V → Fin r, #(rainbow χ H) ≤ b) :
    #H*r.factorial ≤ r^r*b := by
  by_cases j : H.Nonempty
  · obtain ⟨e,i⟩ := j
    have l : r ≤ Fintype.card V := (w i).ge.trans (card_le_univ e)
    have v := weighted w h
    have f : r^(Fintype.card V) = r^r*r^(Fintype.card V-r) := by
      rw [← pow_add,Nat.add_sub_of_le l]
    rw [f,← mul_assoc,mul_right_comm (r^r) _ b] at v
    exact Nat.le_of_mul_le_mul_right v (by positivity)
  · rw [not_nonempty_iff_eq_empty.mp j,card_empty,zero_mul]
    exact Nat.zero_le _

#print axioms weighted
#print axioms extraction
end Bounds1157.Partite
