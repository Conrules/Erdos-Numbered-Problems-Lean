import ErdosGraph3.StarCubicFactors
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Arithmetic tests for individual components

Each cubic component has even order. Degree balance and
the shifted moment bound put its contacts in a finite range.
We work directly with natural numbers.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

namespace Lift
open Matrix

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {i j k : V} {n : ℕ}


lemma even_cell {m : ℕ} (h : Near G m 3) (i : V) : Even #(cell G i) := by
  let S : Set V := (cell G i : Set V)
  have w (z : S) : (gap G).neighborSet z ⊆ S := by
    intro j e
    exact in_cell.mpr ((in_cell.mp z.property).trans (show (gap G).Adj z j from e).reachable)
  have g (z : S) : Odd (((gap G).induce S).degree z) := by
    have a := degree_induce_of_neighborSet_subset (w z)
    have b : ((gap G).induce S).degree z = 3 := by
      refine Eq.trans ?_ (h.missing z)
      convert a using 1
      congr 1
      apply Subsingleton.elim
    rw [b]
    exact ⟨1,rfl⟩
  have r := ((gap G).induce S).even_card_odd_degree_vertices
  rw [filter_true_of_mem (fun z _ => g z),card_univ] at r
  exact Fintype.card_coe _ ▸ r

structure Test (s t r u : ℕ) : Prop where
  low : 4 ≤ t
  high : t ≤ 64
  ev : Even t
  pos : 0 < r
  left : r ≤ 10
  rev : 0 < u
  right : u ≤ 10
  bal : s*r = t*u
  check : 8*r*u + 2*(s+t) ≤ 128 + s*r

variable (h : Near G 19 3)
include h

theorem possible (e : G.Adj i j) :
    Test #(cell G i) #(cell G j) (toCell G i j) (toCell G j i) :=
  ⟨(sizes h _ (mem_image_of_mem _ (mem_univ j))).1,size_le h j,even_cell h j,
   pos e,ten h i j,pos e.symm,ten h j i,double h i j,
   local_bound h fun a => separated h e.symm (in_cell.mp a)⟩

lemma transfer_deg (e : j ∈ cell G k) :
    toCell G j i = toCell G k i := by
  have f := hits_same h e i
  rw [hit_card,hit_card] at f
  exact Nat.cast_injective (R := ℝ) f

lemma witness (a : 0 < toCell G i j) :
    Test #(cell G i) #(cell G j) (toCell G i j) (toCell G j i) := by
  obtain ⟨z,t⟩ := card_pos.mp a
  have r := possible h ((G.mem_neighborFinset _ _).mp (mem_inter.mp t).2)
  have b := (mem_inter.mp t).1
  rw [transfer_deg h b,← same b] at r
  rwa [show toCell G i z = toCell G i j by rw [toCell,toCell,← same b]] at r
end Lift

#print axioms Lift.even_cell
#print axioms Lift.possible
#print axioms Lift.witness
end Bounds552.Cubic
