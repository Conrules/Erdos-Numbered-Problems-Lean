import ErdosGraph3.InducedSquaresCost

/-!
# From the fifth rank to the sixth

Give zero weight to edges outside a cycle cover and apply the
weighted bound. Deleting a heavy signature class then yields the
next obstruction.
-/

noncomputable section
namespace Bounds614.Squares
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

lemma cover_five (p : Pairs F) (d : Dense F 4) (l : Long z F k)
    (h : Covers F H) (room : 9 ≤ #T) : 16*k ≤ 3*weight z H := by
  let v := contribution (Cycles.cost z) H
  have u : Lower v F k := by
    intro J a
    have t : mass v J = weight z J := by
      apply sum_congr rfl
      intro e i
      exact if_pos (h a i)
    rw [t]
    exact a.bound l
  have b : mass v F ≤ weight z H := by
    have m : mass v F = weight z (F.filter (· ∈ H)) := by
      rw [weight,sum_filter]
      rfl
    rw [m]
    exact weight_le _ (fun _ i => (mem_filter.mp i).2)
  have := rank_five_cost p d u room
  omega

theorem sixth (p : Pairs F) (d : Dense F 5) (l : Long z F k)
    (h : Covers F H) (room : 9 ≤ #T) : 40*k ≤ 7*weight z H := by
  obtain ⟨_,_,a,b,c,u,e⟩ := Cycles.shrink (r:=4) p d l h
  have := cover_five a b c u room
  omega

lemma sixth_tight (p : Pairs F) (t : Tight F 5) (l : Long z F k) (r : 10 ≤ k) :
    40*k ≤ 7*weight z F := by
  have d : Dense F 5 := ⟨t.active,t.size.ge⟩
  have y := Cycles.rank_six p d l (H:=F) (fun _ j => j.sub)
  have := t.size
  have := count_weight z F
  exact sixth p d l (fun _ j => j.sub) (T:=nodes F) (by omega)

lemma transition_arithmetic (p : 10 ≤ k) :
    toll k ≤ n-(k+1)+4 ↔ k + toll k ≤ n+3 := by
  unfold toll
  omega

lemma residue (q r : ℕ) (h : r < 6) :
    toll (6*q+r) = 16*q + (8*r+2*(r%2)+2)/3 := by
  unfold toll
  interval_cases r <;> omega

#print axioms cover_five
#print axioms sixth
#print axioms sixth_tight
#print axioms transition_arithmetic
#print axioms residue
end Bounds614.Squares
