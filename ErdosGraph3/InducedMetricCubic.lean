import ErdosGraph3.InducedMetricExclude

/-!
# The reduced graph is cubic on eight vertices

The three neighbours required at each vertex imply order at most eight.
Neighbours are independent, so four neighbours would use the entire degree budget.
-/

noncomputable section
namespace Bounds614.Metric
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Cycles
variable {w : Finset V → ℕ}

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg)
open Bounds667 (star_card handshake to_pair)
open Bounds667.Growth (Floor)

lemma cubic_bound (l : Boundary.Free (edges G S)) (h : Floor G S 3)
    (b : #(edges G S) = #S+4) (i : x ∈ S) : 3*deg G S x ≤ #S+4 := by
  let A := near G S x
  have v : A ⊆ S := filter_subset _ _
  have d : Disjoint (S \ A) A :=
    Finset.disjoint_left.mpr fun _ j => (mem_sdiff.mp j).2
  have a : #(edges G A) = 0 := Boundary.independent l i
  have j := across G d
  rw [sdiff_union_of_subset v,a,b] at j
  have w := sum_le_sum fun y (u : y ∈ A) => h _ (v u)
  rw [sum_const,smul_eq_mul] at w
  have t := sum_congr (s₁:=A) rfl fun y _ =>
    (show deg G S y = deg G (S \ A) y + deg G A y from by
      rw [←apart _ d,sdiff_union_of_subset v])
  rw [t,sum_add_distrib,handshake,a] at w
  change 3*#A ≤ #S+4
  omega

theorem cubic (l : Boundary.Free (edges G S)) (h : Floor G S 3)
    (b : #(edges G S) = #S+4) :
    #S = 8 ∧ ∀ x ∈ S, deg G S x = 3 := by
  have a := sum_le_sum h
  rw [sum_const,smul_eq_mul,handshake,b] at a
  have v (x) (i : x ∈ S) : deg G S x = 3 := by
    have w := cubic_bound l h b i
    refine (h _ i).eq_or_lt.elim Eq.symm fun q => ?_
    have t := sum_lt_sum h ⟨x,i,q⟩
    rw [sum_const,smul_eq_mul,handshake,b] at t
    omega
  have w := sum_congr (s₁:=S) rfl v
  rw [sum_const,smul_eq_mul,handshake,b] at w
  exact ⟨by omega,v⟩

/-- All vertices are of degree three, and there are eight of them. -/
structure Cubic (G : SimpleGraph V) (S : Finset V) : Prop where
  size : #S = 8
  deg3 : ∀ x ∈ S, deg G S x = 3
  free : Boundary.Free (edges G S)

#print axioms cubic_bound
#print axioms cubic
end Bounds614.Metric
