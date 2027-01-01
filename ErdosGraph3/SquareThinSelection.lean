import ErdosGraph3.SquareThinCount

/-!
# Selecting one assignment for a family of sets

Any family of fewer than 2^d sets admits a choice that hits
every member spanning at least d edges. For m-sets this
bounds the mean original degree in any surviving independent
set by twice the binary logarithm of the order, rounded up.
-/

noncomputable section
namespace Bounds667.Square
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds552 (Thin thin_of_no_cycle)
open Bounds544.Shearer (deg)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w u : V} {n N m k p q r t a b d i j : ℕ}

variable [Fintype V]

theorem selection (h : Thin G) (F : Finset (Finset V)) (a : #F < 2^d) :
    ∃ σ, ∀ S ∈ F, Miss G S σ → #(edges G S) < d := by
  by_contra! t
  let U := F.filter fun S => d ≤ #(edges G S)
  let N := Fintype.card (Finset (Finset V))
  have c : univ ⊆ U.biUnion (bad G) := by
    intro σ _
    obtain ⟨S,i,j,r⟩ := t σ
    exact mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨i,r⟩,mem_filter.mpr ⟨mem_univ _,j⟩⟩
  have b := (card_le_card c).trans card_biUnion_le
  rw [card_univ] at b
  have f : N * 2^d ≤ #U * N := by
    have w := Nat.mul_le_mul_right (2^d) b
    rw [sum_mul] at w
    refine w.trans ((sum_le_sum (g := fun _ => N) fun S i => ?_).trans_eq ?_)
    · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (mem_filter.mp i).2)).trans (count h S)
    rw [sum_const,smul_eq_mul]
  have e := lt_of_le_of_lt (card_le_card (show U ⊆ F from filter_subset _ _)) a
  rw [mul_comm N] at f
  exact f.not_gt (Nat.mul_lt_mul_of_pos_right e (show 0 < N from Fintype.card_pos))

theorem choose_size (h : Thin G) (m : ℕ) (l : Fintype.card V ≤ 2^b) :
    ∃ σ, ∀ S : Finset V, #S = m → Miss G S σ → #(edges G S) ≤ b*m := by
  have a : #(univ.powersetCard m : Finset (Finset V)) < 2^(b*m+1) := by
    rw [card_powersetCard,card_univ,pow_succ,pow_mul]
    have t := (Nat.choose_le_pow (Fintype.card V) m).trans (Nat.pow_le_pow_left l m)
    exact t.trans_lt (by have : 0 < (2^b)^m := by positivity
                         omega)
  obtain ⟨σ,r⟩ := selection h _ a
  exact ⟨σ,fun S e j => Nat.le_of_lt_succ
    (r S (mem_powersetCard.mpr ⟨subset_univ _,e⟩) j)⟩
#print axioms selection
#print axioms choose_size
end Bounds667.Square
