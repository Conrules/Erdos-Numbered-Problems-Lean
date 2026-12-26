import ErdosGraph3.TriangleSignalPart0
import ErdosGraph3.TriangleSignalPart1
import ErdosGraph3.TriangleSignalPart2
import ErdosGraph3.TriangleSignalPart3
import ErdosGraph3.TriangleSignalPart4
import ErdosGraph3.TriangleSignalPart5
import ErdosGraph3.TriangleSignalPart6
import ErdosGraph3.TriangleOrbit77
import ErdosGraph3.TrianglePropagate
import ErdosGraph3.TriangleParts77
import ErdosGraph3.TriangleMinimum
import Mathlib.Tactic.FinCases

/-!
# A kernel check of h₃(7) ≤ 77

This independently verifies the upper bounds of Exoo and Goedgebeur
for seven and eight colours using their explicit order-77 graph.
https://arxiv.org/abs/1805.06713

The colour reduction and the two implications in TrianglePropagate
are sufficient here. We do not assume that Droogendijk's procedure
raises the chromatic number in general.
-/

namespace Bounds1013
open Bounds1011

namespace Example
open Check

theorem all_cases : ∀ j, Rejected (rep j) := by
  intro j
  fin_cases j
  · exact reject0
  · exact reject1
  · exact reject2
  · exact reject3
  · exact reject4
  · exact reject5
  · exact reject6
  · exact reject7
  · exact reject8
  · exact reject9
  · exact reject10
  · exact reject11
  · exact reject12
  · exact reject13
  · exact reject14
  · exact reject15
  · exact reject16
  · exact reject17
  · exact reject18
  · exact reject19
  · exact reject20
  · exact reject21
  · exact reject22
  · exact reject23
  · exact reject24
  · exact reject25
  · exact reject26
  · exact reject27
  · exact reject28
  · exact reject29
  · exact reject30
  · exact reject31
  · exact reject32
  · exact reject33
  · exact reject34
  · exact reject35
  · exact reject36
  · exact reject37
  · exact reject38
  · exact reject39
  · exact reject40
  · exact reject41
  · exact reject42
  · exact reject43
  · exact reject44
  · exact reject45
  · exact reject46
  · exact reject47
  · exact reject48
  · exact reject49

theorem leftover (j : Fin 50) (i : ℕ) (hi : (core ^^^ rep j).testBit i) :
    5 ≤ i ∧ i < 40 ∧ (rep j).testBit i = false := by
  have hx := congrArg (fun w : ℕ => w.testBit i) (rep_small j)
  simp only [Nat.testBit_and] at hx
  have hc : core.testBit i = true := by
    rw [Nat.testBit_xor] at hi
    cases ha : core.testBit i <;> cases hb : (rep j).testBit i <;> simp_all
  have hl : 5 ≤ i := by
    by_contra! hi5
    have ht : ∀ t : Fin 5, ¬ core.testBit t.val := by decide
    exact ht ⟨i,hi5⟩ hc
  have hu : i < 40 := by
    by_contra! h
    have he := (by decide : core < 2^40).trans_le (Nat.pow_le_pow_right (by decide) h)
    simp [Nat.testBit_eq_false_of_lt he] at hc
  exact ⟨hl,hu,by simpa [Nat.testBit_xor,hc] using hi⟩

theorem seven : Needs G 6 := by
  intro c hc
  obtain ⟨f,hf⟩ := normalize hc
  obtain ⟨d,j,hd,hj⟩ := representatives hf
  apply all_cases j
  refine ⟨_,_,_,_,hd.guard 0,hd.guard 1,hd.guard 2,hd.guard 3,?_,consistent hd⟩
  intro i hi
  obtain ⟨hl,hu,hz⟩ := leftover j i hi
  have h5 := hd.range i hl hu
  have h4 : reduced d i ≠ 4 := by
    intro h
    have := hj i ⟨hl,hu,h⟩
    simp [hz] at this
  have h : reduced d i = 0 ∨ reduced d i = 1 ∨ reduced d i = 2 ∨ reduced d i = 3 := by
    omega
  rcases h with h|h|h|h
  · exact Or.inl ⟨hl,hu,h⟩
  · exact Or.inr (Or.inl ⟨hl,hu,h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hl,hu,h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hl,hu,h⟩))

theorem seed : Seed 6 77 645 35 14 :=
  ⟨V, inferInstance, G, inferInstance, X, Y, inferInstance, inferInstance,
    free, seven, left, right, disj, Fintype.card_fin _, pairs, nx, ny⟩

theorem realized : Realized 6 77 :=
  ⟨V, inferInstance, G, Fintype.card_fin _, free, seven, colour, proper⟩

end Example

theorem seven : h3 7 ≤ 77 := Example.realized.bound
theorem eight : h3 8 ≤ 155 := Example.realized.lift.bound

theorem iterated_seven (t : ℕ) : h3 (7+t) ≤ 78*2^t-1 := by
  rw [show 7+t = 6+t+1 by omega]
  exact (Example.realized.iterate t).bound

#print axioms Example.seven
#print axioms Example.seed
#print axioms seven
#print axioms eight
#print axioms iterated_seven
end Bounds1013
