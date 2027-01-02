import ErdosGraph3.InducedCoverTable

/-!
# Using a finite certificate on arbitrary vertices

Each of the seven patterns provides a length lower bound.
The edges are specified by adjacency, independently of the ambient
type or any chosen ordering on its vertices.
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

variable {g : Fin 10 → V}

def Stem (G : SimpleGraph V) (f : Fin 10 → V) : Prop :=
  G.Adj (f 0) (f 2) ∧
  G.Adj (f 1) (f 3) ∧
  G.Adj (f 0) (f 4) ∧
  G.Adj (f 1) (f 5) ∧
  G.Adj (f 4) (f 5) ∧
  G.Adj (f 2) (f 6) ∧
  G.Adj (f 3) (f 7) ∧
  G.Adj (f 4) (f 8) ∧
  G.Adj (f 5) (f 9)

def Middle (G : SimpleGraph V) (f : Fin 10 → V) : Prop :=
  (G.Adj (f 0) (f 1) ∧
   G.Adj (f 2) (f 3)) ∨
  (G.Adj (f 0) (f 3) ∧
   G.Adj (f 1) (f 2))

def Last (G : SimpleGraph V) (f : Fin 10 → V) : Prop :=
  (G.Adj (f 6) (f 8) ∧
   G.Adj (f 6) (f 9) ∧
   G.Adj (f 7) (f 8) ∧
   G.Adj (f 7) (f 9)) ∨
  (G.Adj (f 6) (f 7) ∧
   G.Adj (f 6) (f 9) ∧
   G.Adj (f 8) (f 7) ∧
   G.Adj (f 8) (f 9)) ∨
  (G.Adj (f 6) (f 7) ∧
   G.Adj (f 6) (f 8) ∧
   G.Adj (f 9) (f 7) ∧
   G.Adj (f 9) (f 8))

def LongCycles (G : SimpleGraph V) (f : Fin 10 → V) : Prop :=
  G.Adj (f 0) (f 1) ∧
  G.Adj (f 0) (f 2) ∧
  G.Adj (f 0) (f 3) ∧
  G.Adj (f 1) (f 4) ∧
  G.Adj (f 1) (f 5) ∧
  G.Adj (f 2) (f 6) ∧
  G.Adj (f 2) (f 7) ∧
  G.Adj (f 3) (f 8) ∧
  G.Adj (f 3) (f 9) ∧
  G.Adj (f 4) (f 6) ∧
  G.Adj (f 5) (f 7) ∧
  G.Adj (f 4) (f 8) ∧
  G.Adj (f 5) (f 9) ∧
  G.Adj (f 6) (f 9) ∧
  G.Adj (f 7) (f 8)

lemma lift_pair (h : ∀ i, g i ∈ S) (i j) (e : G.Adj (g i) (g j)) :
    ({i,j} : Finset (Fin 10)).image g ∈ edges G S := by
  rw [image_insert,image_singleton]
  exact to_pair (h _) (h _) e

/-- Either kind of embedding gives the required inequality. -/
def Present (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ g : Fin 10 → V, Function.Injective g ∧ (∀ i, g i ∈ S) ∧
    ((Stem G g ∧ Middle G g ∧ Last G g) ∨ LongCycles G g)

set_option maxHeartbeats 1600000 in
theorem sufficient (p : Present G S) (l : Lower w (edges G S) k) :
    6*k ≤ mass w (edges G S) := by
  obtain ⟨f,h,m,v⟩ := p
  rcases v with ⟨a,b|b,c|c|c⟩ | a
  · refine obstruction valid0 h ?_ l
    obtain ⟨e02,e13,e04,e15,e45,e26,e37,e48,e59⟩ := a
    obtain ⟨e01,e23⟩ := b
    obtain ⟨e68,e69,e78,e79⟩ := c
    intro i
    fin_cases i
    · exact lift_pair m 0 2 e02
    · exact lift_pair m 1 3 e13
    · exact lift_pair m 0 4 e04
    · exact lift_pair m 1 5 e15
    · exact lift_pair m 4 5 e45
    · exact lift_pair m 0 1 e01
    · exact lift_pair m 2 3 e23
    · exact lift_pair m 2 6 e26
    · exact lift_pair m 3 7 e37
    · exact lift_pair m 4 8 e48
    · exact lift_pair m 5 9 e59
    · exact lift_pair m 6 8 e68
    · exact lift_pair m 6 9 e69
    · exact lift_pair m 7 8 e78
    · exact lift_pair m 7 9 e79
  · refine obstruction valid1 h ?_ l
    obtain ⟨e02,e13,e04,e15,e45,e26,e37,e48,e59⟩ := a
    obtain ⟨e01,e23⟩ := b
    obtain ⟨e67,e69,e87,e89⟩ := c
    intro i
    fin_cases i
    · exact lift_pair m 0 2 e02
    · exact lift_pair m 1 3 e13
    · exact lift_pair m 0 4 e04
    · exact lift_pair m 1 5 e15
    · exact lift_pair m 4 5 e45
    · exact lift_pair m 0 1 e01
    · exact lift_pair m 2 3 e23
    · exact lift_pair m 2 6 e26
    · exact lift_pair m 3 7 e37
    · exact lift_pair m 4 8 e48
    · exact lift_pair m 5 9 e59
    · exact lift_pair m 6 7 e67
    · exact lift_pair m 6 9 e69
    · exact lift_pair m 8 7 e87
    · exact lift_pair m 8 9 e89
  · refine obstruction valid2 h ?_ l
    obtain ⟨e02,e13,e04,e15,e45,e26,e37,e48,e59⟩ := a
    obtain ⟨e01,e23⟩ := b
    obtain ⟨e67,e68,e97,e98⟩ := c
    intro i
    fin_cases i
    · exact lift_pair m 0 2 e02
    · exact lift_pair m 1 3 e13
    · exact lift_pair m 0 4 e04
    · exact lift_pair m 1 5 e15
    · exact lift_pair m 4 5 e45
    · exact lift_pair m 0 1 e01
    · exact lift_pair m 2 3 e23
    · exact lift_pair m 2 6 e26
    · exact lift_pair m 3 7 e37
    · exact lift_pair m 4 8 e48
    · exact lift_pair m 5 9 e59
    · exact lift_pair m 6 7 e67
    · exact lift_pair m 6 8 e68
    · exact lift_pair m 9 7 e97
    · exact lift_pair m 9 8 e98
  · refine obstruction valid3 h ?_ l
    obtain ⟨e02,e13,e04,e15,e45,e26,e37,e48,e59⟩ := a
    obtain ⟨e03,e12⟩ := b
    obtain ⟨e68,e69,e78,e79⟩ := c
    intro i
    fin_cases i
    · exact lift_pair m 0 2 e02
    · exact lift_pair m 1 3 e13
    · exact lift_pair m 0 4 e04
    · exact lift_pair m 1 5 e15
    · exact lift_pair m 4 5 e45
    · exact lift_pair m 0 3 e03
    · exact lift_pair m 1 2 e12
    · exact lift_pair m 2 6 e26
    · exact lift_pair m 3 7 e37
    · exact lift_pair m 4 8 e48
    · exact lift_pair m 5 9 e59
    · exact lift_pair m 6 8 e68
    · exact lift_pair m 6 9 e69
    · exact lift_pair m 7 8 e78
    · exact lift_pair m 7 9 e79
  · refine obstruction valid4 h ?_ l
    obtain ⟨e02,e13,e04,e15,e45,e26,e37,e48,e59⟩ := a
    obtain ⟨e03,e12⟩ := b
    obtain ⟨e67,e69,e87,e89⟩ := c
    intro i
    fin_cases i
    · exact lift_pair m 0 2 e02
    · exact lift_pair m 1 3 e13
    · exact lift_pair m 0 4 e04
    · exact lift_pair m 1 5 e15
    · exact lift_pair m 4 5 e45
    · exact lift_pair m 0 3 e03
    · exact lift_pair m 1 2 e12
    · exact lift_pair m 2 6 e26
    · exact lift_pair m 3 7 e37
    · exact lift_pair m 4 8 e48
    · exact lift_pair m 5 9 e59
    · exact lift_pair m 6 7 e67
    · exact lift_pair m 6 9 e69
    · exact lift_pair m 8 7 e87
    · exact lift_pair m 8 9 e89
  · refine obstruction valid5 h ?_ l
    obtain ⟨e02,e13,e04,e15,e45,e26,e37,e48,e59⟩ := a
    obtain ⟨e03,e12⟩ := b
    obtain ⟨e67,e68,e97,e98⟩ := c
    intro i
    fin_cases i
    · exact lift_pair m 0 2 e02
    · exact lift_pair m 1 3 e13
    · exact lift_pair m 0 4 e04
    · exact lift_pair m 1 5 e15
    · exact lift_pair m 4 5 e45
    · exact lift_pair m 0 3 e03
    · exact lift_pair m 1 2 e12
    · exact lift_pair m 2 6 e26
    · exact lift_pair m 3 7 e37
    · exact lift_pair m 4 8 e48
    · exact lift_pair m 5 9 e59
    · exact lift_pair m 6 7 e67
    · exact lift_pair m 6 8 e68
    · exact lift_pair m 9 7 e97
    · exact lift_pair m 9 8 e98
  · refine obstruction valid6 h ?_ l
    obtain ⟨e01,e02,e03,e14,e15,e26,e27,e38,e39,e46,e57,e48,e59,e69,e78⟩ := a
    intro i
    fin_cases i
    · exact lift_pair m 0 1 e01
    · exact lift_pair m 0 2 e02
    · exact lift_pair m 0 3 e03
    · exact lift_pair m 1 4 e14
    · exact lift_pair m 1 5 e15
    · exact lift_pair m 2 6 e26
    · exact lift_pair m 2 7 e27
    · exact lift_pair m 3 8 e38
    · exact lift_pair m 3 9 e39
    · exact lift_pair m 4 6 e46
    · exact lift_pair m 5 7 e57
    · exact lift_pair m 4 8 e48
    · exact lift_pair m 5 9 e59
    · exact lift_pair m 6 9 e69
    · exact lift_pair m 7 8 e78

#print axioms lift_pair
#print axioms sufficient
end Bounds614.Packing
