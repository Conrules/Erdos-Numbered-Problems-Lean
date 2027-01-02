import ErdosGraph3.InducedBoundarySelect

/-!
# A graph of pairs of odd endpoints

When the classes are individually small, no set of three or fewer
compressed edges can be dense.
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

def draw (E : Finset (Finset V)) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ({x,y} : Finset V) ∈ E
  symm := ⟨by rintro x y ⟨u,j⟩; exact ⟨u.symm,by rwa [pair_comm]⟩⟩
  loopless := ⟨by intro x h; exact h.1 rfl⟩

lemma represented (p : Pairs E) : edges (draw E) (nodes E) = E := by
  ext e
  constructor
  · intro i
    obtain ⟨x,_,y,_,j,rfl⟩ := edge_rep i
    exact j.2
  intro i
  obtain ⟨x,y,n,rfl⟩ := card_eq_two.mp (p _ i)
  have u := in_nodes i
  exact Bounds667.to_pair (u (by simp : x ∈ ({x,y} : Finset V)))
    (u (by simp : y ∈ ({x,y} : Finset V))) ⟨n,i⟩

def Free (E : Finset (Finset V)) := ∀ ⦃J⦄, J ⊆ E → Dense J 0 → 4 ≤ #J

lemma free (l : Long z F k) (q : Pairs (compressed F))
    (v : Set.InjOn (ends F) (signatures F))
    (b : ∀ α ∈ signatures F, classWeight z F α ≤ m) (w : 3*m < 2*k) :
    Free (compressed F) := by
  intro J u h
  have a := dense_weight l q v u h
  have r := sum_le_sum fun α (j : α ∈ select F J) => b α (select_sub _ _ j)
  rw [sum_const,smul_eq_mul,select_card u v] at r
  by_contra! g
  have := Nat.mul_le_mul_right m (by omega : #J ≤ 3)
  omega

#print axioms represented
#print axioms free
end Bounds614.Boundary
