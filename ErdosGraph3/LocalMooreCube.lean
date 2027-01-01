import ErdosGraph3.LocalMooreToggle

/-!
# The cube starts the alternating construction

The eight-vertex cube has codegrees at most two and admits
the initial choice of three distinguished vertices.
-/

noncomputable section
namespace Bounds667.Moore
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg backward deg_add)
open Bounds552 (Thin)
open scoped Classical

namespace Cube

def hood (x : Fin 8) : Finset (Fin 8) := match x.val with
  | 0 => {1,2,4}
  | 1 => {0,3,5}
  | 2 => {3,0,6}
  | 3 => {2,1,7}
  | 4 => {5,6,0}
  | 5 => {4,7,1}
  | 6 => {7,4,2}
  | 7 => {6,5,3}
  | _ => ∅

lemma loop : ∀ x, x ∉ hood x := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma two_rows : ∀ x y, (y ∈ hood x → x ∈ hood y ∧ hood x ∩ hood y = ∅) ∧
    (x ≠ y → #(hood x ∩ hood y) ≤ 2) := by decide

def graph : SimpleGraph (Fin 8) where
  Adj x y := y ∈ hood x
  symm := ⟨fun {x y} h => ((two_rows x y).1 h).1⟩
  loopless := ⟨loop⟩

lemma row_eq (x : Fin 8) : near graph univ x = hood x := by
  ext y
  simp only [mem_near,mem_univ,true_and]
  rfl

lemma triangle_free : Square.NoTri graph := by
  intro x y z a b c
  have i : z ∈ hood x ∩ hood y := mem_inter.mpr ⟨c,b⟩
  rw [((two_rows x y).1 a).2] at i
  exact notMem_empty _ i

lemma pair_cap : Pair.Cap graph 3 := by
  intro x y e S
  refine lt_of_le_of_lt (card_le_card ?_) (Nat.lt_succ_of_le ((two_rows x y).2 e))
  intro z i
  obtain ⟨j,k⟩ := (@mem_inter (Fin 8) (fun a b => Classical.propDecidable (a=b)) _ _ _).mp i
  exact mem_inter.mpr ⟨(mem_near.mp j).2,(mem_near.mp k).2⟩

lemma turn : Toggle graph 0 7 1 := by
  refine ⟨by decide,by decide,by decide,show 7 ∉ hood 0 by decide,show 1 ∉ hood 7 by decide,?_⟩
  intro S
  refine le_trans (card_le_card ?_) (by decide : #(hood 0 ∩ hood 7) ≤ 1)
  intro z i
  obtain ⟨j,k⟩ := (@mem_inter (Fin 8) (fun a b => Classical.propDecidable (a=b)) _ _ _).mp i
  exact mem_inter.mpr ⟨(mem_near.mp j).2,(mem_near.mp k).2⟩

theorem size : #(edges graph univ) = 12 := by
  have total : (∑ x, #(hood x)) = 24 := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
    decide
  have h := handshake graph univ
  simp only [deg,row_eq,total] at h
  omega

end Cube
#print axioms Cube.triangle_free
#print axioms Cube.pair_cap
#print axioms Cube.turn
#print axioms Cube.size
end Bounds667.Moore
