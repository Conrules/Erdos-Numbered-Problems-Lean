import ErdosGraph3.InducedMetricCubic

/-!
# A reduction for the fifth change of value

In a graph of excess four with short total length, the length constraint
survives on a triangle-free cubic graph of order eight. The parity rule
survives whenever it holds at the start.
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

lemma small_order (p : Pairs F) (t : Tight F 4)
    (l : ∀ x ∈ nodes F, 3 ≤ inc F x) : #(nodes F) ≤ 8 := by
  have a := sum_le_sum l
  rw [sum_const,smul_eq_mul,count p,t.size] at a
  omega

theorem normalize (p : Pairs F) (d : Dense F 4) (l : Lower w F k)
    (m : 2*mass w F < 11*k) (room : 9 ≤ #T) :
    ∃ G : SimpleGraph V, ∃ S v, Cubic G S ∧ Lower v (edges G S) k ∧
      mass v (edges G S) ≤ mass w F ∧
      ∀ z, RootParity z w F → RootParity z v (edges G S) := by
  obtain ⟨E,v,a,t,f,b,r,c⟩ := suppress p d l m
  have u := small_order a t c
  have h : ¬ T ⊆ nodes E := fun q => by have := card_le_card q; omega
  obtain ⟨x,_,i⟩ := not_subset.mp h
  have q := free a ⟨t.active,t.size.ge⟩ f (by omega) i
  let G := Boundary.draw E
  have g : edges G (nodes E) = E := Boundary.represented a
  have y : Floor G (nodes E) 3 := by
    intro z j
    rw [←star_card G j,g]
    exact c _ j
  have a' : Boundary.Free (edges G (nodes E)) := by rwa [g]
  obtain ⟨z,o⟩ := cubic a' y (by rw [g,t.size])
  refine ⟨G,nodes E,v,⟨z,o,a'⟩,?_⟩
  rw [g]
  exact ⟨f,b,r⟩

theorem parity_even (a : Cubic G S) (u : RootParity z w (edges G S))
    (e : Even (mass w (edges G S))) : ∀ s ∈ edges G S, Even (w s) := by
  have h := (even_sum_iff_even_card_odd (s:=edges G S) w).mp e
  have b : (edges G S).filter (fun e => Odd (w e)) =
      (edges G S).filter (z ∈ ·) := filter_congr (fun v i => u v i)
  rw [b] at h
  intro s j
  by_contra l
  have i := edge_subset j ((u _ j).mp (Nat.not_even_iff_odd.mp l))
  rw [star_card G i,a.deg3 z i] at h
  exact (by decide : ¬Even (3:ℕ)) h

#print axioms small_order
#print axioms normalize
#print axioms parity_even
end Bounds614.Metric
