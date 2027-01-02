import ErdosGraph3.InducedCoverBound

/-!
# Seven certificates for graphs on ten vertices

Each family uses edge indices in the order of the corresponding
list of pairs. All checks use kernel reduction.
-/

noncomputable section
namespace Bounds614.Packing
open Finset SimpleGraph Real
open scoped Classical

/-
In layouts 0 to 5, the last four vertices form a square. The cases
are indexed by adjacency of 0 and 1 and the choice of the vertex
opposite 6 on the square. Layout 6 has no square.
-/

def pairs0 : Fin 15 → Finset (Fin 10) :=
  ![{0,2},{1,3},{0,4},{1,5},{4,5},{0,1},{2,3},{2,6},
    {3,7},{4,8},{5,9},{6,8},{6,9},{7,8},{7,9}]

def family0 : Fin 6 → Finset (Fin 15) :=
  ![{2,3,4,5},{4,9,10,11,12},{0,1,5,6},{0,2,7,9,11},{1,3,8,10,14},{6,7,8,12,14}]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
theorem valid0 : Valid pairs0 family0 := by decide

def pairs1 : Fin 15 → Finset (Fin 10) :=
  ![{0,2},{1,3},{0,4},{1,5},{4,5},{0,1},{2,3},{2,6},
    {3,7},{4,8},{5,9},{6,7},{6,9},{8,7},{8,9}]

def family1 : Fin 6 → Finset (Fin 15) :=
  ![{2,3,4,5},{4,9,10,14},{0,1,5,6},{0,2,6,8,9,13},{1,3,8,10,11,12},{11,12,13,14}]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
theorem valid1 : Valid pairs1 family1 := by decide

def pairs2 : Fin 15 → Finset (Fin 10) :=
  ![{0,2},{1,3},{0,4},{1,5},{4,5},{0,1},{2,3},{2,6},
    {3,7},{4,8},{5,9},{6,7},{6,8},{9,7},{9,8}]

def family2 : Fin 6 → Finset (Fin 15) :=
  ![{2,3,4,5},{4,9,10,14},{0,1,5,6},{0,2,7,9,12},{1,3,8,10,13},{6,7,8,11}]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
theorem valid2 : Valid pairs2 family2 := by decide

def pairs3 : Fin 15 → Finset (Fin 10) :=
  ![{0,2},{1,3},{0,4},{1,5},{4,5},{0,3},{1,2},{2,6},
    {3,7},{4,8},{5,9},{6,8},{6,9},{7,8},{7,9}]

def family3 : Fin 6 → Finset (Fin 15) :=
  ![{0,1,5,6},{0,2,3,4,6},{1,3,8,10,14},{2,5,8,9,13},{4,9,10,11,12},{11,12,13,14}]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
theorem valid3 : Valid pairs3 family3 := by decide

def pairs4 : Fin 15 → Finset (Fin 10) :=
  ![{0,2},{1,3},{0,4},{1,5},{4,5},{0,3},{1,2},{2,6},
    {3,7},{4,8},{5,9},{6,7},{6,9},{8,7},{8,9}]

def family4 : Fin 6 → Finset (Fin 15) :=
  ![{4,9,10,14},{0,2,3,4,6},{0,1,5,6},{1,3,8,10,11,12},{2,5,8,9,13},{11,12,13,14}]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
theorem valid4 : Valid pairs4 family4 := by decide

def pairs5 : Fin 15 → Finset (Fin 10) :=
  ![{0,2},{1,3},{0,4},{1,5},{4,5},{0,3},{1,2},{2,6},
    {3,7},{4,8},{5,9},{6,7},{6,8},{9,7},{9,8}]

def family5 : Fin 6 → Finset (Fin 15) :=
  ![{0,1,5,6},{0,2,3,4,6},{1,3,8,10,13},{2,5,8,9,11,12},{4,9,10,14},{11,12,13,14}]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
theorem valid5 : Valid pairs5 family5 := by decide

def pairs6 : Fin 15 → Finset (Fin 10) :=
  ![{0,1},{0,2},{0,3},{1,4},{1,5},{2,6},{2,7},{3,8},
    {3,9},{4,6},{5,7},{4,8},{5,9},{6,9},{7,8}]

def family6 : Fin 6 → Finset (Fin 15) :=
  ![{0,1,3,5,9},{0,2,4,8,12},{1,2,6,7,14},{3,4,10,11,14},{5,6,10,12,13},{7,8,9,11,13}]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
theorem valid6 : Valid pairs6 family6 := by decide

#print axioms valid0
#print axioms valid1
#print axioms valid2
#print axioms valid3
#print axioms valid4
#print axioms valid5
#print axioms valid6
end Bounds614.Packing
