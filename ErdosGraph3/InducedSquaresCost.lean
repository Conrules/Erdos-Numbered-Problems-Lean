import ErdosGraph3.InducedSquaresInteger

/-!
# The fifth transition and its parity correction

Suppression preserves parity. If the compressed total has to be
even, each length is even and the odd-threshold estimate applies
after division by two.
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

/-- The number of edge lengths needed for the fifth transition. -/
def toll (k : ℕ) := (8*k+2*(k%2)+2)/3

theorem rank_five_cost (p : Pairs F) (d : Dense F 4) (l : Lower w F k) (room : 9 ≤ #T) :
    16*k ≤ 3*mass w F := by
  by_cases m : 2*mass w F < 11*k
  · obtain ⟨G,A,v,g,j,y,_⟩ := normalize p d l m room
    obtain ⟨c,u,a,b,_⟩ := pullback g j
    have := systolic a
    omega
  omega

lemma integral_cost {c : Bool} {u : Fin 12 → ℕ} (l : Loops c u (2*k)) (r : 10 ≤ k)
    (e : Even (total u) → ∀ i, Even (u i)) (h : total u ≤ 2*m) :
    toll k ≤ m := by
  have b := systolic l
  unfold toll
  by_cases o : Odd k
  · obtain ⟨q,z⟩ := o
    by_contra! d
    have j : Even (total u) := Nat.even_iff.mpr (by omega)
    obtain ⟨v,a,t⟩ := halve l (e j)
    have := odd_cost a ⟨q,z⟩ (by omega)
    omega
  have := Nat.even_iff.mp (Nat.not_odd_iff_even.mp o)
  omega

theorem parity_cost (p : Pairs F) (d : Dense F 4) (l : Lower w F k)
    (room : 9 ≤ #T) (r : 10 ≤ k) (u : RootParity z w F) (h : mass w F ≤ 2*m) :
    toll k ≤ m := by
  by_cases b : 2*mass w F < 11*k
  · obtain ⟨G,A,v,g,j,y,t⟩ := normalize p d l b room
    obtain ⟨c,f,a,e,q⟩ := pullback g j
    exact integral_cost a r (fun i => q (parity_even g (t z u) (e ▸ i))) (by omega)
  unfold toll
  omega

theorem fifth (p : Pairs F) (t : Tight F 4) (l : Long z F k) (r : 10 ≤ k)
    (h : weight z F ≤ 2*m) : toll k ≤ m := by
  have d : Dense F 4 := ⟨t.active,t.size.ge⟩
  have i : Lower (Cycles.cost z) F k := fun _ j => l j.sub j.active j.even
  have u : RootParity z (Cycles.cost z) F := by
    intro e _
    by_cases a : z ∈ e <;> simp [Cycles.cost,a]
  have y := Cycles.rank_five p d l (H:=F) (fun _ j => j.sub)
  have := t.size
  have := count_weight z F
  exact parity_cost p d i (T:=nodes F) (by omega) r u h

#print axioms rank_five_cost
#print axioms integral_cost
#print axioms parity_cost
#print axioms fifth
end Bounds614.Squares
