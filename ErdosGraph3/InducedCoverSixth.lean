import ErdosGraph3.InducedCoverTree

/-!
# The sharp rank-six inequality

The seven certificates cover all remaining possibilities from
the ten-vertex reduction. Deletion of a heavy signature class
then gives a necessary estimate for the next transition.
-/

noncomputable section
namespace Bounds614.Packing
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

open Six

open Squares (Face Link List4)

theorem classify (g : Ten G S) : Present G S := by
  by_cases e : Square G S
  · exact square_case g e
  exact tree_case g e

/-- For any nonnegative integral length function, if every
nonempty even set has length at least 2k then total length is
at least 6k. The auxiliary set supplies enough vertex labels for
splitting vertices of high degree. -/
theorem rank_six_cost (p : Pairs F) (d : Dense F 5) (l : Lower w F k)
    (room : 10 ≤ #T) : 6*k ≤ mass w F := by
  by_contra! m
  obtain ⟨_,_,_,g,a,b⟩ := Six.normalize p d l m room
  exact (not_le.mpr b) (sufficient (classify g) a)

lemma cover_six (p : Pairs F) (d : Dense F 5) (l : Long z F k)
    (h : Covers F H) (room : 10 ≤ #T) : 6*k ≤ weight z H := by
  let v := contribution (Cycles.cost z) H
  have u : Lower v F k := by
    intro J a
    have t : mass v J = weight z J := by
      apply sum_congr rfl
      intro e i
      exact if_pos (h a i)
    rw [t]
    exact a.bound l
  have m : mass v F = weight z (F.filter (· ∈ H)) := by
    rw [weight,sum_filter]
    rfl
  have b := rank_six_cost p d u room
  rw [m] at b
  exact b.trans (weight_le _ (fun _ i => (mem_filter.mp i).2))

theorem seventh (p : Pairs F) (d : Dense F 6) (l : Long z F k)
    (h : Covers F H) (room : 10 ≤ #T) : 108*k ≤ 17*weight z H := by
  obtain ⟨_,_,a,b,c,u,e⟩ := Cycles.shrink (r:=5) p d l h
  have := cover_six a b c u room
  omega

lemma enough (p : Pairs F) (t : Tight F r) (l : Long z F k)
    (b : r+10 ≤ k) : 10 ≤ #(nodes F) := by
  obtain ⟨J,a⟩ := row (r:=r) p ⟨t.active,t.size.ge⟩
  have := (a.bound l).trans (weight_le z a.sub)
  have := count_weight z F
  have := t.size
  omega

theorem sixth_barrier (g : Avoids G S k) (p : 3000 ≤ k) (h : #S+4 < 4*k) :
    #(edges G S) ≤ target (#S) k + 5 := by
  by_contra! a
  obtain ⟨z,F,d,t,l,b⟩ := Wide.threshold (r:=5) g p (by omega) (by omega)
  have r := enough d t l (by omega)
  have := cover_six d ⟨t.active,t.size.ge⟩ l (H:=F) (fun _ j => j.sub) r
  omega

theorem seventh_barrier (g : Avoids G S k) (p : 3000 ≤ k) (h : 17*#S+85 < 71*k) :
    #(edges G S) ≤ target (#S) k + 6 := by
  by_contra! a
  obtain ⟨z,F,d,t,l,b⟩ := Wide.threshold (r:=6) g p (by omega) (by omega)
  have r := enough d t l (by omega)
  have := seventh d ⟨t.active,t.size.ge⟩ l (H:=F) (fun _ j => j.sub) r
  omega

#print axioms classify
#print axioms rank_six_cost
#print axioms cover_six
#print axioms seventh
#print axioms enough
#print axioms sixth_barrier
#print axioms seventh_barrier
end Bounds614.Packing
