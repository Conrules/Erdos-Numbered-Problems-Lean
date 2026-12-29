import ErdosGraph3.DiagonalGrid
import ErdosGraph3.JoinThetaCube

/-!
# Recognizing the cube plus its long diagonal

Send the two anchors to the full row and column. Alternate
the indexing of the two internal paths so that the three
off-diagonal matchings in the six-cycle line up.
-/

noncomputable section
namespace Bounds766.Diagonal
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven Bounds766.Brown
open Bounds766.Growth Bounds766.Sampling
open scoped Classical

open Join
variable {V : Type*} {G : SimpleGraph V} {u v : Fin 4 ↪ V}

def number : Nodes 2 0 → Fin 4 ⊕ Fin 4
  | .inl false => .inl 0
  | .inl true => .inr 0
  | .inr (.inl (.inl false)) => .inr 1
  | .inr (.inl (.inl true)) => .inl 1
  | .inr (.inl (.inr (i,false))) => .inl (![2,3] i)
  | .inr (.inl (.inr (i,true))) => .inr (![3,2] i)
  | .inr (.inr j) => Fin.elim0 j

lemma number_inj : Function.Injective number := by
  suffices h : Function.LeftInverse (Sum.elim Join.left Join.right) number from h.injective
  rintro ((_ | _) | (((_ | _) | ⟨i,_ | _⟩) | j)) <;> try rfl
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  exact Fin.elim0 j

lemma Grid.distinct (h : Grid G u v) : Function.Injective (Sum.elim u v) := by
  rintro (i|i) (j|j) e
  · exact congrArg Sum.inl (u.injective e)
  · exact (h.separate i j e).elim
  · exact (h.separate j i e.symm).elim
  exact congrArg Sum.inr (v.injective e)

theorem Grid.contained (h : Grid G u v) : cone 2 0 ⊑ G := by
  refine isContained_iff_exists_le_comap.mpr ⟨⟨_,h.distinct.comp number_inj⟩,?_⟩
  rw [cone,fromEdgeSet_le]
  rintro _ ⟨⟨(_ | (((_ | _) | ⟨i,_ | _⟩) | j) | a | ⟨p,b⟩),rfl⟩,_⟩
  · exact h.on
  · exact h.off 0 1 (by decide)
  · exact (h.off 1 0 (by decide)).symm
  · fin_cases i
    · exact (h.off 2 0 (by decide)).symm
    exact (h.off 3 0 (by decide)).symm
  · fin_cases i
    · exact h.off 0 3 (by decide)
    exact h.off 0 2 (by decide)
  · exact Fin.elim0 j
  · exact Fin.elim0 a
  fin_cases p <;> fin_cases b
  · exact (h.off 2 1 (by decide)).symm
  · exact (h.off 3 1 (by decide)).symm
  · exact h.off 2 3 (by decide)
  · exact h.off 3 2 (by decide)
  · exact (h.off 1 3 (by decide)).symm
  exact (h.off 1 2 (by decide)).symm

#print axioms number_inj
#print axioms Grid.contained
end Bounds766.Diagonal
