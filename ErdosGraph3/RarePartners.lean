import ErdosGraph3.ClippedLinear
import ErdosGraph3.BridgeLinear

/-!
# Pairs with few common red neighbours

Use global codegrees, even when counting pairs inside a smaller set. All
tip pairs of red books in an H₅-free graph are among these pairs. For a
fixed centre the partners have at most two links each to its neighbourhood.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {A B U I S Y : Finset V} {T E : Finset W} {x y z : V} {N F D d : ℕ}
  {X r p L q β : ℝ}
variable [Fintype V]

def partners (G : SimpleGraph V) (S : Finset V) (x : V) :=
  S.filter (fun y => deg G (near G univ x) y ≤ 2)

def pairs (G : SimpleGraph V) (S : Finset V) := ∑ x ∈ S, #(partners G S x)

lemma symmetric (G : SimpleGraph V) (x y : V) :
    deg G (near G univ x) y = deg G (near G univ y) x := by
  have e : near G (near G univ x) y = near G (near G univ y) x := by
    ext v
    simp [and_comm]
  rw [deg,deg,e]

lemma pmono (G : SimpleGraph V) (sub : A ⊆ S) (x : V) :
    partners G A x ⊆ partners G S x := filter_subset_filter _ sub

lemma pair_insert (G : SimpleGraph V) (hx : x ∉ A) :
    pairs G (insert x A) ≤ pairs G A + 2 * #(partners G (insert x A) x) := by
  have e (y : V) : #(partners G (insert x A) y) =
      (if deg G (near G univ x) y ≤ 2 then 1 else 0) + #(partners G A y) := by
    rw [symmetric G x y,partners,filter_insert]
    split
    · rw [card_insert_of_notMem (by simp [hx]),add_comm]
      rfl
    rw [zero_add]
    rfl
  unfold pairs
  rw [sum_insert hx]
  have r : ∑ y ∈ A, #(partners G (insert x A) y) = #(partners G A x) + pairs G A := by
    simp_rw [e,sum_add_distrib]
    simp [partners,pairs]
  rw [r]
  have s := card_le_card (pmono G (subset_insert x A) x)
  unfold pairs at *
  omega

#print axioms symmetric
#print axioms pair_insert
end Bounds567.Packing.Rare
