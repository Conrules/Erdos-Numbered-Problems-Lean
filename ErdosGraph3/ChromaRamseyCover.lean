import ErdosGraph3.ChromaRamseyBase

/-!
# Counting the two constant edge patterns

Each forbidden set of coordinates removes at most two
colourings per assignment on the complementary coordinates.
The coordinate sets in this covering bound need not be
different.
-/

noncomputable section
namespace Bounds87
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B : Finset V} {x y : V} {n k m l r t d b : ℕ} {a c p q ε : ℝ}

variable [Fintype V] [Fintype W]

def bad (B : Finset V) : Finset (Finset V) :=
  (univ \ B).powerset ∪ (univ \ B).powerset.image fun t => t ∪ B

lemma bad_mono (h : B ⊆ T ∨ Disjoint T B) : T ∈ bad B := by
  rw [bad,mem_union]
  rcases h with l|l
  · right
    exact mem_image.mpr ⟨T \ B,mem_powerset.mpr
      (sdiff_subset_sdiff (subset_univ _) le_rfl),sdiff_union_of_subset l⟩
  left
  exact mem_powerset.mpr fun _ i => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp l i⟩

lemma bad_card (B : Finset V) :
    #(bad B) * 2^#B ≤ 2 * 2^Fintype.card V := by
  have i := card_sdiff_add_card_eq_card (subset_univ B)
  rw [card_univ] at i
  refine (Nat.mul_le_mul_right _ ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))).trans ?_
  rw [card_powerset,← two_mul,Nat.mul_assoc,← pow_add,i]

lemma covering (F : W → Finset V) (l : ∀ w, #(F w) = m)
    (h : ∀ T : Finset V, ∃ w, F w ⊆ T ∨ Disjoint T (F w)) :
    2^m ≤ Fintype.card W * 2 := by
  have g : (univ : Finset V).powerset ⊆ univ.biUnion (fun w => bad (F w)) := by
    intro T _
    obtain ⟨w,b⟩ := h T
    exact mem_biUnion.mpr ⟨w,mem_univ _,bad_mono b⟩
  have t := (card_le_card g).trans card_biUnion_le
  rw [card_powerset,card_univ] at t
  have z := Nat.mul_le_mul_right (2^m) t
  rw [sum_mul] at z
  have a (w : W) (_i : w ∈ (univ : Finset W)) :
      #(bad (F w))*2^m ≤ 2 * 2^Fintype.card V := by
    simpa only [l] using bad_card (F w)
  have b := z.trans (sum_le_sum a)
  rw [sum_const,smul_eq_mul,card_univ,←Nat.mul_assoc,Nat.mul_comm (2^Fintype.card V)] at b
  exact Nat.le_of_mul_le_mul_right b (by positivity)

#print axioms bad_mono
#print axioms bad_card
#print axioms covering
end Bounds87
