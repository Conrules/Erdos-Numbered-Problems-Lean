import ErdosGraph3.InducedSixTwins

/-!
# The ten-vertex reduction

Any failure of the proposed rank-six bound gives a cubic graph
on ten vertices, without triangles or repeated neighbourhoods.
-/

noncomputable section
namespace Bounds614.Six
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

open Bounds614.Metric

variable {U W R' : Finset V} {u v : V}

/-- The ten-vertex case after minimum degree reduction and splitting. -/
structure Ten (G : SimpleGraph V) (S : Finset V) : Prop where
  size : #S = 10
  deg3 : ∀ z ∈ S, deg G S z = 3
  free : Boundary.Free (edges G S)
  twins : Set.InjOn (near G S) S

lemma Ten.edge_count (g : Ten G S) : #(edges G S) = 15 := by
  have a := sum_congr (s₁:=S) rfl g.deg3
  rw [handshake,sum_const,smul_eq_mul,g.size] at a
  omega

lemma Ten.non_triangle (g : Ten G S) (i : x ∈ S) (j : y ∈ S) (h : z ∈ S)
    (e : G.Adj x y) (b : G.Adj x z) : ¬ G.Adj y z := by
  intro a
  have d := Boundary.independent g.free i
  have v := to_pair (mem_near.mpr ⟨j,e⟩) (mem_near.mpr ⟨h,b⟩) a
  have := card_pos.mpr (show (edges G (near G S x)).Nonempty from ⟨_,v⟩)
  omega

theorem normalize (p : Pairs F) (d : Dense F 5) (l : Lower w F k)
    (m : mass w F < 6*k) (room : 10 ≤ #T) :
    ∃ G : SimpleGraph V, ∃ S v, Ten G S ∧ Lower v (edges G S) k ∧
      mass v (edges G S) < 6*k := by
  obtain ⟨E,w',a,t,f,b,r⟩ := minimum_three p d l m
  obtain ⟨H,v,i,j,u,q,c⟩ := regularize a t f b r room
  have h : #(nodes H) = 10 := by
    have y := sum_congr (s₁:=nodes H) rfl c
    rw [count i,sum_const,smul_eq_mul,j.size] at y
    omega
  let G := Boundary.draw H
  have g : edges G (nodes H) = H := Boundary.represented i
  have y (z) (e : z ∈ nodes H) : deg G (nodes H) z = 3 := by
    rw [←star_card G e,g]
    exact c _ e
  have l' : Lower v (edges G (nodes H)) k := by rwa [g]
  have m' : mass v (edges G (nodes H)) < 6*k := by rwa [g]
  refine ⟨G,nodes H,v,⟨h,y,?_,?_⟩,l',m'⟩
  · rw [g]
    exact no_three i ⟨j.active,j.size.ge⟩ u q
  intro x s z t e
  by_contra a
  exact no_twins h y l' m' s t a e

#print axioms Bounds614.Six.Ten.edge_count
#print axioms Bounds614.Six.Ten.non_triangle
#print axioms normalize
end Bounds614.Six
