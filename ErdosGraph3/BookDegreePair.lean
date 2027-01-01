import ErdosGraph3.BookDegreeIndependence
import ErdosGraph3.BipartiteCount

/-!
# Common neighbours and the degree second moment

The common-neighbour hypothesis on all pairs serves two purposes.
It controls the number of triangles on each edge and it gives an
upper bound for the second moment by the identity from Erdős 558.
-/

noncomputable section
namespace Bounds159.Weight
open Finset SimpleGraph Real RamseyGaps RamseyGaps.Trace
open Bounds544.Shearer (deg backward deg_add residual total flip twice)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T P Q : Finset V}
  {x y z : V} {k m n d a b r t : ℕ}

open Bounds558.Extremal (co hit co_self second)
variable [Fintype V] [DecidableRel G.Adj]

def Pair (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :=
  ∀ ⦃x y : V⦄, x ≠ y → co G x y ≤ t

lemma near_univ (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    near G univ x = G.neighborFinset x := by
  ext y
  simp only [mem_near,mem_univ,true_and,mem_neighborFinset]

theorem Pair.book (p : Pair G t) : Book G univ (t+1) := by
  intro x _ y _ e
  rw [near_univ,near_univ]
  exact Nat.lt_succ_of_le (p e.ne)

lemma Pair.row (p : Pair G t) (x : V) :
    (∑ y, co G x y) ≤ G.degree x + (Fintype.card V-1)*t := by
  rw [← add_sum_erase _ _ (mem_univ x),co_self]
  have h := sum_le_sum (s := univ.erase x)
    (f := co G x) (g := fun _ => t) fun _ i => p (mem_erase.mp i).1.symm
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ x),card_univ] at h
  exact Nat.add_le_add_left h _

theorem Pair.moment (p : Pair G t) :
    (∑ x, G.degree x ^ 2) ≤
      (∑ x, G.degree x) + Fintype.card V * ((Fintype.card V-1)*t) := by
  have a := second G univ
  simp only [hit,inter_univ,card_neighborFinset_eq_degree] at a
  have b := sum_le_sum (s := univ) fun x _ => p.row x
  rwa [sum_add_distrib,sum_const,smul_eq_mul,card_univ,← a] at b
#print axioms Pair.book
#print axioms Pair.row
#print axioms Pair.moment
end Bounds159.Weight
