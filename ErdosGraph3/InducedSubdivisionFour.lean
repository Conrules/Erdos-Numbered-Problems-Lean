import ErdosGraph3.InducedSubdivisionIntervals
import Mathlib.Data.Fin.VecNotation

/-!
# Opposite pairs in the complete graph on four vertices

Give opposite edges equal lengths, with the three distinct pairs
receiving lengths summing to k. Every triangle then has length k.
-/

noncomputable section
namespace Bounds614.Subdivision
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg)
open Bounds667 (edges edge_rep edge_subset star_card pair_mem to_pair)
open Sum (inl inr)
open Assembly (Supported Exterior Witness)
variable {B E : Type} {A : Finset B} {P Q : Finset E}
  {S T Y : Finset (B ⊕ E × ℕ)} {e f : E} {x y z : B}
  {k n m d p q r t i j : ℕ}

def tail4 : Fin 6 → Fin 4 := ![0,2,0,1,0,1]
def head4 : Fin 6 → Fin 4 := ![1,3,2,3,3,2]
def color4 : Fin 6 → Fin 3 := ![0,0,1,1,2,2]

def four_ends (e f : Fin 6) : Finset (Fin 4) := {tail4 e,head4 e,tail4 f,head4 f}

lemma proper4 : ∀ e, tail4 e ≠ head4 e := by decide

lemma two4 : ∀ e f : Fin 6, e ≠ f → 3 ≤ #(four_ends e f) := by decide

lemma opposite4 : ∀ e f : Fin 6, e ≠ f → color4 e = color4 f →
    4 ≤ #(four_ends e f) := by decide

def len4 (k : ℕ) (a : Fin 3) := if a = 0 then k-2*(k/3) else k/3

lemma lower4 (k : ℕ) (a : Fin 3) : k/3 ≤ len4 k a := by
  unfold len4
  split <;> omega

def tetra (k : ℕ) (p : 24 ≤ k) : Network (Fin 4) (Fin 6) where
  src := tail4
  dst := head4
  span e := len4 k (color4 e)
  proper := proper4
  large := fun e => le_trans (by omega : 2 ≤ k/3) (lower4 k (color4 e))

lemma all_colors (k : ℕ) : ∑ a : Fin 3, len4 k a = k := by
  simp [len4,Fin.sum_univ_succ]
  omega

lemma all_edges (p : 24 ≤ k) : total (tetra k p) univ = 2*k := by
  simp [total,tetra,len4,color4,Fin.sum_univ_succ]
  omega

#print axioms proper4
#print axioms two4
#print axioms opposite4
#print axioms all_colors
#print axioms all_edges
end Bounds614.Subdivision
