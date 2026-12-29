import ErdosGraph3.JoinThetaPattern
import ErdosGraph3.Q3Bits

/-!
# Identifying the cube with one long diagonal

The two lists index opposite colour classes. Every pair off
the diagonal is an edge, as is the pair at index zero.
There are exactly thirteen edges, so these account for all
of them. Q3 uses the Boolean-vector definition of problem 86.
-/

noncomputable section
namespace Bounds766.Join
open Finset SimpleGraph Bounds766.Squares Bounds766.Theta
open scoped Classical

open Bounds567.Cube

def left : Fin 4 → Nodes 2 0 :=
  ![.inl false,inner (.inl true),inner (.inr (0,false)),inner (.inr (1,false))]

def right : Fin 4 → Nodes 2 0 :=
  ![.inl true,inner (.inl false),inner (.inr (1,true)),inner (.inr (0,true))]

lemma actual (p : Labels 2 0) : label p ∈ (cone 2 0).edgeSet := by
  rw [cone,(edgeSet_eq_iff _ _).mpr ⟨rfl,label_simple (t := 2) (k := 0)⟩]
  exact ⟨p,rfl⟩

lemma spoke (z : Vert 2) :
    (cone 2 0).Adj (.inl (shade (k := 0) (.inl z))) (inner z) :=
  actual (.inr (.inl (.inl z)))

lemma path (i : Fin 2) :
    (cone 2 0).Adj (inner (.inl false)) (inner (.inr (i,false))) ∧
    (cone 2 0).Adj (inner (.inr (i,false))) (inner (.inr (i,true))) ∧
    (cone 2 0).Adj (inner (.inr (i,true))) (inner (.inl true)) :=
  ⟨actual (.inr (.inr (.inr (0,i)))),actual (.inr (.inr (.inr (1,i)))),
    actual (.inr (.inr (.inr (2,i))))⟩

theorem off_diagonal (a b : Fin 4) (e : a ≠ b) :
    (cone 2 0).Adj (left a) (right b) := by
  fin_cases a <;> fin_cases b <;> try exact (e rfl).elim
  · exact spoke (.inl false)
  · exact spoke (.inr (1,true))
  · exact spoke (.inr (0,true))
  · exact (spoke (.inl true)).symm
  · exact (path 1).2.2.symm
  · exact (path 0).2.2.symm
  · exact (spoke (.inr (0,false))).symm
  · exact (path 0).1.symm
  · exact (path 0).2.1
  · exact (spoke (.inr (1,false))).symm
  · exact (path 1).1.symm
  exact (path 1).2.1

theorem cube_inside_cone : Q3 ⊑ cone 2 0 := by
  refine cube_of_arrays left right ?_ ?_ ?_ off_diagonal
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [left,inner]
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [right,inner]
  intro a b
  fin_cases a <;> fin_cases b <;> simp [left,right,inner]

lemma diagonal : (cone 2 0).Adj (left 0) (right 0) := actual (.inl ())

#print axioms off_diagonal
#print axioms cube_inside_cone
#print axioms diagonal
end Bounds766.Join
