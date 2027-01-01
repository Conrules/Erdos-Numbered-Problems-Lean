import ErdosGraph3.LocalBicliqueComparison

/-!
# Walks from a distinguished set

For Erdős 667, count walks of length two starting and ending
in A and using a middle vertex in S. Both endpoints may be
the same. All sums are over finite sets in the ambient graph.
-/

noncomputable section
namespace Bounds667.Moore
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg backward deg_add)
open Bounds552 (Thin)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S A B T L P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

def row (G : SimpleGraph V) (S A : Finset V) (x : V) :=
  ∑ y ∈ near G S x, deg G A y

def common (G : SimpleGraph V) (S : Finset V) (x y : V) :=
  #(near G S x ∩ near G S y)

theorem reverse (G : SimpleGraph V) (S A : Finset V) (f : V → V → ℕ) :
    (∑ x ∈ S, ∑ y ∈ near G A x, f x y) =
      ∑ y ∈ A, ∑ x ∈ near G S y, f x y := by
  simp only [near,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  by_cases h : G.Adj x y
  · rw [if_pos h,if_pos h.symm]
  rw [if_neg h,if_neg (mt G.adj_symm h)]

lemma via_common (G : SimpleGraph V) (S A : Finset V) (x : V) :
    row G S A x = ∑ z ∈ A, common G S x z := by
  have l (y : V) : deg G A y = ∑ _ ∈ near G A y, 1 := by simp [deg]
  rw [row,sum_congr rfl (fun y _ => l y),reverse]
  refine sum_congr rfl fun z _ => ?_
  have h : near G (near G S x) z = near G S x ∩ near G S z := by
    ext y
    simp only [mem_near,mem_inter]
    tauto
  simp [h,common]

theorem moment (G : SimpleGraph V) (S A : Finset V) :
    ∑ x ∈ A, row G S A x = ∑ y ∈ S, (deg G A y)^2 := by
  unfold row
  rw [reverse]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_const,smul_eq_mul,sq]
#print axioms reverse
#print axioms via_common
#print axioms moment
end Bounds667.Moore
