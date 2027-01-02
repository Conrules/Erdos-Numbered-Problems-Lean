import ErdosGraph3.InducedSquaresLayout

/-!
# The cube and the Wagner graph

Fix edge labels for both graphs. The first eight edges run along
a Hamiltonian cycle. The last four are a matching.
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

def coord (cube : Bool) : Fin 8 → Bool × Fin 4 :=
  if cube then ![(false,0),(false,2),(false,1),(false,3),(true,3),(true,1),(true,2),(true,0)]
  else ![(false,0),(false,2),(true,2),(true,3),(false,3),(false,1),(true,1),(true,0)]

def src (cube : Bool) : Fin 12 → Fin 8 :=
  if cube then ![0,1,2,3,4,5,6,7,0,1,2,4]
  else ![0,1,2,3,4,5,6,7,0,1,2,3]

def dst (cube : Bool) : Fin 12 → Fin 8 :=
  if cube then ![1,2,3,4,5,6,7,0,3,6,5,7]
  else ![1,2,3,4,5,6,7,0,4,5,6,7]

def ends (c : Bool) (i : Fin 12) : Finset (Fin 8) := {src c i, dst c i}

set_option maxRecDepth 2500 in
lemma coord_inj (c : Bool) : Function.Injective (coord c) := by
  change ∀ i j, coord c i = coord c j → i = j
  cases c <;> decide

lemma proper (c : Bool) : ∀ i, src c i ≠ dst c i := by
  cases c <;> decide

set_option maxRecDepth 2500 in
set_option maxHeartbeats 800000 in
lemma ends_inj (c : Bool) : Function.Injective (ends c) := by
  change ∀ i j, ends c i = ends c j → i = j
  cases c <;> decide

lemma adjacent (c : Bool) :
    ∀ i, joined c (coord c (src c i)) (coord c (dst c i)) := by
  cases c <;> decide

/-- The two possible graphs are the cube and the Wagner graph.
The first eight edges in each labelling form a Hamiltonian cycle. -/
theorem classification (h : Cubic G S) :
    ∃ (c : Bool) (g : Fin 8 → V), Function.Injective g ∧
      (∀ i, g i ∈ S) ∧ ∀ i, G.Adj (g (src c i)) (g (dst c i)) := by
  obtain ⟨c,u,t,a,b⟩ := layout h
  exact ⟨c,u ∘ coord c,t.comp (coord_inj c),fun _ => a _,fun i => b _ _ (adjacent c i)⟩

#print axioms coord_inj
#print axioms proper
#print axioms ends_inj
#print axioms adjacent
#print axioms classification
end Bounds614.Squares
