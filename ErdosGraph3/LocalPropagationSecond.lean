import ErdosGraph3.LocalPropagationReciprocal
import ErdosGraph3.LocalMooreChain

/-!
# All second steps of Erdős 667 and Erdős 159

A power saving for C₄ versus a clique gives the second
strict comparison for every p ≥ 4. Conversely the comparison
at p = 4 already implies that saving. Success at any starting
order persists at every larger order.
-/

noncomputable section
namespace Bounds667.Propagation
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps RamseyGaps.Trace Filter
open Bounds544.Shearer (deg deg_add)
variable {V : Type} {G : SimpleGraph V} {S A T : Finset V}
  {x y : V} {p q k m a n t d r b : ℕ}

open Flags (Dense shrink)
variable {u v z C : ℝ}

theorem inherits (l : 4 ≤ p) (h : Square.PowerSaving) : c p 2 < c p 3 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Flags.second (by omega)]
  push_cast
  rw [show (4:ℝ)+d-2 = 2+d by ring]
  exact strict (by norm_num) (Square.middle_iff.mpr h) d

/-- One positive power saving is equivalent to all second comparisons. -/
theorem all_second :
    (∀ p : ℕ, 4 ≤ p → c p 2 < c p 3) ↔ Square.PowerSaving := by
  constructor
  · intro h
    apply Square.middle_iff.mp
    rw [← four_bounds.2.1]
    exact h 4 le_rfl
  exact fun h _ l => inherits l h

theorem four_forces (h : Strict 4) (l : 4 ≤ p) : c p 2 < c p 3 :=
  inherits l (Square.middle_iff.mp (four_iff.mp h))

theorem later (l : 4 ≤ p) (h : c p 2 < c p 3) (s : p ≤ n) : c n 2 < c n 3 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le s
  have b : (2:ℝ) < p := by exact_mod_cast (show 2 < p by omega)
  rw [Flags.second (by omega)] at h ⊢
  rw [Nat.cast_add,show (p:ℝ)+d-2 = p-2+d by ring]
  exact strict (sub_pos.mpr b) h d

#print axioms inherits
#print axioms all_second
#print axioms four_forces
#print axioms later
end Bounds667.Propagation
