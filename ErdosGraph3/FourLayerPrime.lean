import ErdosGraph3.FourLayerLabels

/-!
# Layouts over prime fields

For primes p congruent to 3 modulo 4 and larger than 16, the
four squares 1,4,9,16 are enough for the construction.
-/

noncomputable section
namespace Bounds766.Layers
open Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

lemma label_ne {a b : ℕ} (ha : a < p) (hb : b < p) (ne : a ≠ b) :
    (a:ZMod p) ≠ b := by
  intro h
  have e := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] at e
  exact ne e

theorem layout_exists (large : 17 ≤ p) (mod : p % 4 = 3) :
    Nonempty (Layout (ZMod p)) := by
  have neg : ¬ IsSquare (-1:ZMod p) :=
    fun h => (ZMod.exists_sq_eq_neg_one_iff.mp h) mod
  have two : (2:ZMod p) ≠ 0 := by
    simpa using label_ne (a := 2) (b := 0) (by omega : 2 < p) (by omega) (by decide)
  have u : Nonempty (Cut (ZMod p)) := by
    apply cut_exists (a := (↑(1:ℕ):ZMod p)) (b := ↑(4:ℕ)) (c := ↑(9:ℕ)) (d := ↑(16:ℕ)) neg
    · exact ⟨1,by norm_num⟩
    · exact ⟨2,by norm_num⟩
    · exact ⟨3,by norm_num⟩
    · exact ⟨4,by norm_num⟩
    all_goals
      first | rw [← Nat.cast_zero (R := ZMod p)]; apply label_ne <;> omega
            | apply label_ne <;> omega
  obtain ⟨C⟩ := u
  exact ⟨C.layout neg two⟩

#print axioms layout_exists
end Bounds766.Layers
