import ErdosGraph3.InducedCoverSixth

/-!
# Petersen graph lengths for all residue classes

Split the fifteen paths into five triples. Give each triple
length floor(k/5) per path, plus one unit per path on the first
k mod 5 triples. The total is exactly 3k.
-/

noncomputable section
namespace Bounds614.Petersen
open Finset SimpleGraph Real
open scoped Classical

open Subdivision
open Cycles
open Assembly (Witness)

variable {P Q J : Finset (Fin 15)} {A : Finset (Fin 10)} {k n t m : ℕ}


def src : Fin 15 → Fin 10 := ![0,1,2,3,4,0,1,2,3,4,5,6,7,8,9]

def dst : Fin 15 → Fin 10 := ![1,2,3,4,0,5,6,7,8,9,7,8,9,5,6]

def edge (i : Fin 15) : Finset (Fin 10) := {src i,dst i}

lemma proper : ∀ i, src i ≠ dst i := by decide

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
lemma distinct : Function.Injective edge := by
  change ∀ i j, edge i = edge j → i = j
  decide

/-- Each pentagon uses every class exactly once. -/
def group : Fin 15 → Fin 5 := ![0,1,2,3,4,2,3,4,0,1,3,4,0,1,2]

def delta (r : Fin 5) (i : Fin 15) : ℕ := if group i < r then 1 else 0

lemma delta_sum : ∀ r : Fin 5, ∑ i, delta r i = 3*r.val := by decide

def residue (k : ℕ) : Fin 5 := ⟨k%5,Nat.mod_lt _ (by decide)⟩

def net (k : ℕ) (p : 60 ≤ k) : Network (Fin 10) (Fin 15) where
  src := src
  dst := dst
  span i := k/5 + delta (residue k) i
  proper := proper
  large _ := by omega

lemma length (p : 60 ≤ k) (P : Finset (Fin 15)) :
    total (net k p) P = #P * (k/5) + ∑ i ∈ P, delta (residue k) i := by
  simp only [total,net,sum_add_distrib,sum_const,smul_eq_mul]

theorem length_all (p : 60 ≤ k) : total (net k p) univ = 3*k := by
  rw [length,card_univ,Fintype.card_fin,delta_sum]
  have r : (residue k).val = k%5 := rfl
  omega

#print axioms proper
#print axioms distinct
#print axioms delta_sum
#print axioms length_all
end Bounds614.Petersen
