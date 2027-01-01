import ErdosGraph3.TriangleInterfaceConfined

/-!
# Doubled labels and the order of the replacement

The gain is at most the number of doubled labels plus
the number of unused points. Among any five doubled labels
some three are independent, by the binomial bound R(3,4) ≤ 10.
-/

noncomputable section
namespace Bounds544.Interface
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {X A B D I J M : Finset V} {Y P Q T U : Finset W}
  {a b c d e x y z i j k : V} {u v w r s : W} {F : Finset V → Finset W}

variable (h : Rule G X H Y F)
include h

lemma Rule.pairwise (p : A ⊆ X) :
    (A : Set V).PairwiseDisjoint (cell F) :=
  fun _ i _ j e => h.cells (p i) (p j) e

lemma Rule.packed (p : A ⊆ doubles F X) :
    #(A.biUnion (cell F)) = #A * 2 := by
  rw [card_biUnion (h.pairwise (fun _ i => original (p i))),
    sum_congr rfl (g := fun _ => 2) (fun _ i => size (p i)),sum_const,smul_eq_mul]

theorem Rule.account :
    #Y ≤ #X + #(doubles F X) + #(free F X Y) := by
  have s : #(X.biUnion (cell F)) ≤ #X + #(doubles F X) := by
    rw [card_biUnion (h.pairwise Subset.rfl),doubles]
    calc
      _ ≤ ∑ x ∈ X, (1 + if #(cell F x) = 2 then 1 else 0) := by
        refine sum_le_sum fun x i => ?_
        have t := h.fibre i
        split <;> omega
      _ = _ := by rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_boole,Nat.cast_id]
  have a := card_sdiff_add_card_eq_card (h.all Subset.rfl)
  unfold free
  omega

theorem Rule.triple (p : A ⊆ doubles F X) (l : #A = 5) : ¬ Limited Gᶜ A 2 := by
  intro t
  have r : A ⊆ X := fun _ j => original (p j)
  have u := h.all r
  have b : Avoid H (A.biUnion (cell F)) 2 3 :=
    ⟨h.fresh.restrict u,h.restrict u (h.indexed r) t⟩
  have a := b.binomial
  rw [h.packed p,l] at a
  exact (by decide : ¬5*2 < (2+3).choose 2) a

#print axioms Rule.packed
#print axioms Rule.account
#print axioms Rule.triple
end Bounds544.Interface
