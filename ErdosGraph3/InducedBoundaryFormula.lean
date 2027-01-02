import ErdosGraph3.InducedBoundaryIntegral

/-!
# Erdős 614 through the fourth change of value

The exceptional class k = 3 modulo 4 needs one more exterior vertex
than the rounded real-valued estimate predicts. The construction and
upper bound agree for all orders satisfying 11n+33 < 38k.
-/

noncomputable section
namespace Bounds614.Boundary
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Cycles
variable {α β γ : Tag V} {I J' K' : Finset (Tag V)}

theorem exceptional (p : 3000 ≤ k) (h : 4*n+8 = 13*k+1) :
    IsLeast (Orders n k) (n.choose 2 - (target n k + 3)) := by
  apply Assembly.minimal (Subdivision.tetra_witness (by omega) (by omega))
  intro G a
  simpa only [card_univ,Fintype.card_fin] using boundary_upper a p (by simpa only [card_univ,Fintype.card_fin] using h)

def answer (n k : ℕ) :=
  if k + Nine.lengthSum k ≤ n+2 then n.choose 2 - (target n k + 4)
  else Subdivision.answer n k

theorem through_fourth (p : 3000 ≤ k) (h : 11*n+33 < 38*k) :
    IsLeast (Orders n k) (answer n k) := by
  unfold answer
  split
  · rename_i l
    exact Nine.nine_exact p l h
  rename_i l
  by_cases u : 4*n+8 < 13*k
  · exact Window.extended p u
  have y : 4*n+8 = 13*k+1 := by
    by_contra v
    exact l (Nine.jump.mpr ⟨by omega,v⟩)
  have e : Subdivision.bonus n k = 3 := by unfold Subdivision.bonus; split_ifs <;> omega
  rw [Subdivision.answer,e]
  exact exceptional p y

/-- Original degree formulation of Erdős 614, with the fourth jump
at k + 9 floor(k/4) + (0,3,5,8)[k mod 4] − 2. -/
theorem erdos614_range (p : 3000 ≤ k) (h : 11*n+33 < 38*k) :
    IsLeast {m : ℕ | ∃ G : SimpleGraph (Fin n), #G.edgeFinset = m ∧
      ∀ S : Finset (Fin n), #S = k+2 → ∃ v : S, k ≤ (G.induce (S : Set (Fin n))).degree v}
      (answer n k) :=
  through_fourth p h

#print axioms exceptional
#print axioms through_fourth
#print axioms erdos614_range
end Bounds614.Boundary
