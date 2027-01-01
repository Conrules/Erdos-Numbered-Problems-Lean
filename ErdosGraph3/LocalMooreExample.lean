import ErdosGraph3.LocalMooreNecessary

/-!
# An explicit obstruction at order fifteen

The two-row checks certify a simple graph without triangles or
squares. All finite checks use Lean reduction.
-/

noncomputable section
namespace Bounds667.Moore
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg backward deg_add)
open Bounds552 (Thin)
open scoped Classical

namespace Order15

def hood (x : Fin 15) : Finset (Fin 15) := match x.val with
  | 0 => {5,9,13,14}
  | 1 => {5,8,10,12}
  | 2 => {3,7,9,10}
  | 3 => {2,8,11,14}
  | 4 => {6,10,11,13}
  | 5 => {0,1,7,11}
  | 6 => {4,7,12,14}
  | 7 => {2,5,6}
  | 8 => {1,3,13}
  | 9 => {0,2,12}
  | 10 => {1,2,4}
  | 11 => {3,4,5}
  | 12 => {1,6,9}
  | 13 => {0,4,8}
  | 14 => {0,3,6}
  | _ => ∅

lemma loop : ∀ x, x ∉ hood x := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma two_rows : ∀ x y, (y ∈ hood x → x ∈ hood y ∧ hood x ∩ hood y = ∅) ∧
    (x ≠ y → #(hood x ∩ hood y) ≤ 1) := by decide

def graph : SimpleGraph (Fin 15) where
  Adj x y := y ∈ hood x
  symm := ⟨fun {x y} h => ((two_rows x y).1 h).1⟩
  loopless := ⟨loop⟩

lemma row_eq (x : Fin 15) : near graph univ x = hood x := by
  ext y
  simp only [mem_near,mem_univ,true_and]
  rfl

lemma triangle_free : Square.NoTri graph := by
  intro x y z a b c
  have i : z ∈ hood x ∩ hood y := mem_inter.mpr ⟨c,b⟩
  rw [((two_rows x y).1 a).2] at i
  exact notMem_empty _ i

lemma square_free : Thin graph := by
  intro x y a b e i j k l
  exact card_le_one.mp ((two_rows x y).2 e) a (mem_inter.mpr ⟨i,j⟩) b (mem_inter.mpr ⟨k,l⟩)

end Order15
#print axioms Order15.triangle_free
#print axioms Order15.square_free
end Bounds667.Moore
