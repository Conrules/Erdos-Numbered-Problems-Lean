import ErdosGraph3.EvenRamseyCycles
import ErdosGraph3.BalancedSharp
import ErdosGraph3.EvenCircuitCount

/-!
# An even cycle in a balanced complete bipartite graph

A balanced pair with parts of size d contains a cycle of
length 2d. This supplies a coarse finite upper bound at
all lengths and a sharp leading bound at length four.
-/

noncomputable section
namespace Bounds555
open Finset SimpleGraph Function Bounds572
open scoped Classical

variable {V W A B C D : Type} {d k m n q r s t : ℕ}

open Bounds567.Packing Bounds714

def divide (i : Fin (2*d)) : Fin d ⊕ Fin d :=
  if i.val % 2 = 0 then .inl ⟨i.val/2,by omega⟩ else .inr ⟨i.val/2,by omega⟩

lemma divide_inj : Injective (divide (d := d)) := by
  intro i j h
  simp only [divide] at h
  split at h <;> split at h <;> simp only [Sum.inl.injEq,Sum.inr.injEq,
    reduceCtorEq,Fin.ext_iff] at h <;> omega

variable [NeZero d]

theorem Hamilton : Wheel (completePair d d) divide := by
  intro i
  have c : (i+1).val = i.val+1 ∨ (i.val+1 = 2*d ∧ (i+1).val = 0) := by
    by_cases b : i.val+1 < 2*d
    · exact .inl (inc_lt b)
    have e : i.val+1 = 2*d := by omega
    have z := Nat.pos_of_ne_zero (NeZero.ne d)
    exact .inr ⟨e,by rw [plus_one (by omega),e,Nat.mod_self]⟩
  simp only [divide]
  split <;> split <;> first | omega | simp [completePair,completeBipartiteGraph]

theorem square_bound : ex n d ≤ exPair n d := by
  rw [ex,← Fintype.card_fin n,extremalNumber_le_iff]
  intro G _ h
  have u : (completePair d d).Free G := by
    intro a
    exact h ((from_wheel divide_inj Hamilton).trans a)
  exact card_edgeFinset_le_extremalNumber u

#print axioms divide_inj
#print axioms Hamilton
#print axioms square_bound
end Bounds555
