import ErdosGraph3.OddGraph
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# The binary obstruction and small numbers of colours

If every covering graph has no odd cycle then the tuple of
bicolourings separates every pair of vertices.
-/

namespace Bounds609
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

theorem binary_obstruction (hV : 2^k < Fintype.card V) (G : Fin k → SimpleGraph V)
    (cover : ∀ x y, x ≠ y → ∃ i, (G i).Adj x y) :
    ∃ i v, ∃ c : (G i).Walk v v, c.IsCycle ∧ Odd c.length ∧ c.length ≤ Fintype.card V := by
  classical
  by_contra h
  have hb (i : Fin k) : (G i).Colorable 2 := by
    apply two_colorable_iff_forall_loop_even.mpr
    intro u w
    apply Nat.not_odd_iff_even.mp
    intro hw
    obtain ⟨v,c,hc,ho,_⟩ := exists_odd_cycle w.length w rfl hw
    have hl := hc.support_nodup.length_le_card
    rw [List.length_tail,Walk.length_support,Nat.add_sub_cancel] at hl
    exact h ⟨i,v,c,hc,ho,hl⟩
  let C (i : Fin k) := (hb i).some
  let bits (x : V) (i : Fin k) := C i x
  have hi : Function.Injective bits := by
    intro x y hxy
    by_contra hne
    obtain ⟨i,hi⟩ := cover x y hne
    exact (C i).valid hi (congrFun hxy i)
  have hc := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hc
  exact hV.not_ge hc

theorem short_small (hk : 1 ≤ k) (hs : k < 14) (hV : Fintype.card V = 2^k+1)
    (G : Fin k → SimpleGraph V) (cover : ∀ x y, x ≠ y → ∃ i, (G i).Adj x y) :
    ∃ i v, ∃ c : (G i).Walk v v, c.IsCycle ∧ Odd c.length ∧ c.length ≤ 64*k^2 := by
  obtain ⟨i,v,c,hc,ho,hl⟩ := binary_obstruction (by omega) G cover
  refine ⟨i,v,c,hc,ho,hl.trans ?_⟩
  rw [hV]
  interval_cases k <;> decide

#print axioms short_small
end Bounds609
