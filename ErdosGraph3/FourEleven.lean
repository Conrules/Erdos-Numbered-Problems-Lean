import ErdosGraph3.FourModel

/-!
# Every completely balanced eleven-colouring forces a rainbow K4

The degree d can be any positive integer. Every admissible order is
covered, starting at n = 12. More precisely, at least n^4/429 ordered
injective quadruples have all six colours distinct. Compare the
twelve-colour sufficient bound in Erdos811/SlackTheorems.lean at
github.com/6l5uar/erdos-811.
-/

noncomputable section
namespace Bounds811.Four
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [Nonempty V] {c : V → V → C} {d : ℕ}

theorem order_ge (h : Balanced c d) (hd : 0 < d) : 12 ≤ Fintype.card V := by
  obtain ⟨x⟩ := ‹Nonempty V›
  rw [h.order x,show Fintype.card C = 11 by simp [C]]
  omega

theorem positive_fraction (h : Balanced c d) (hd : 0 < d) :
    Fintype.card V ^ 4 ≤ 429*#(labelled c) := by
  have size := order_ge h hd
  have b := Nat.mul_le_mul_right (Fintype.card V) (Nat.pow_le_pow_left size 3)
  have a : 1728*Fintype.card V ≤ Fintype.card V ^ 4 := by
    rw [show 4 = 3+1 from rfl,pow_succ]
    exact b
  have g := eleven_count h
  omega

theorem rainbow_eleven (h : Balanced c d) (hd : 0 < d) :
    ∃ x y z w : V, [x,y,z,w].Nodup ∧
      [c x y,c x z,c x w,c y z,c y w,c z w].Nodup := by
  have p : 0 < Fintype.card V ^ 4 := by positivity
  have count := positive_fraction h hd
  obtain ⟨⟨x,y,z,w⟩,good⟩ := Finset.card_pos.mp (show 0 < #(labelled c) by omega)
  exact ⟨x,y,z,w,(mem_filter.mp good).2⟩

#print axioms positive_fraction
#print axioms rainbow_eleven
end Bounds811.Four
