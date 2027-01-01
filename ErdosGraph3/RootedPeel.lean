import ErdosGraph3.RootedMiss

/-!
# Large cores and one reduction

A core of size at most four gives a pattern with at
most seven vertices, hence the reserve alone forces it.
For a larger core, a pivot permits one root and its
attached trees to be removed from the pattern.
-/

noncomputable section
namespace Bounds545.Forest
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W}

variable [Nonempty W]

lemma Miss.large (h : Miss n G A B C S) (r : reserve n i ≤ #S) : 5 ≤ #A := by
  by_contra! v
  have w : Limited C S 7 := by
    intro T t c
    by_contra! e
    have l := h.small
    have a : #(A ∪ B) ≤ #T := (card_union_le _ _).trans (by omega)
    exact h.absent (Lands.of_clique G t c a)
  have u : Avoid C S 7 (2*n) := ⟨w,h.other⟩
  have p := u.binomial.trans_le ((Nat.choose_le_pow _ _).trans
    (Nat.pow_le_pow_left (by omega : 7+2*n ≤ 2*n+8) 7))
  unfold reserve at r
  omega

lemma Miss.peel (h : Miss n G A B C S) (b : Tip G A B x Q)
    (u : v ∈ S) (r : reserve n i ≤ #(near C S v)) :
    Miss n G (A.erase x) (B \ Q) C (near C S v) := by
  refine ⟨b.rest h.toPattern,(card_le_card (erase_subset x A)).trans h.size,
    fun a => h.absent (b.lift h.toPattern h.other u
      ((reserve_room _ h.size h.small).trans r) a),
    h.other.restrict (filter_subset _ _)⟩

omit [Nonempty W] in
lemma enough_gap (v : 5 ≤ m) (l : 5 ≤ k) (p : R k m ≤ #S)
    (a : #(ball C S w) ≤ 2*k-2) : R k (m-1) ≤ #(near Cᶜ S w) := by
  have g := RamseyGaps.Clone.step l (by omega : 2 ≤ m-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at g
  have c := complement C S w
  omega

#print axioms Miss.large
#print axioms Miss.peel
#print axioms enough_gap
end Bounds545.Forest
