import ErdosGraph3.LocalMooreExample

/-!
# Sharpness of the last two orders and a counterexample to the next cap

Deleting two adjacent cubic vertices one by one realizes both
bounds. The same graph on all fifteen vertices violates the
next linear bound. This concerns only the finite implication.
-/

noncomputable section
namespace Bounds667.Moore
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg backward deg_add)
open Bounds552 (Thin)
open scoped Classical

namespace Order15

theorem cap : Limit graph 4 3 := Square.local_cap square_free triangle_free

lemma total : (∑ x, #(hood x)) = 52 := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
  decide

theorem size : #(edges graph univ) = 26 := by
  have h := handshake graph univ
  simp only [deg,row_eq,total] at h
  omega

lemma erased (x y : Fin 15) : near graph (univ.erase x) y = (hood y).erase x := by
  rw [← row_eq]
  ext z
  simp only [mem_near,mem_erase,and_assoc]

abbrev A := (univ : Finset (Fin 15)).erase 9
abbrev B := A.erase 12

theorem fourteen_size : #A = 14 ∧ #(edges graph A) = 23 := by
  constructor
  · simp [A]
  have h := remove graph (mem_univ (9 : Fin 15))
  rw [size,deg,row_eq,show #(hood 9)=3 by decide] at h
  have v := Nat.add_left_cancel (h.trans (by decide : 26 = 3+23))
  convert v using 3
  ext z
  simp [A]

theorem thirteen_size : #B = 13 ∧ #(edges graph B) = 21 := by
  have i : (12 : Fin 15) ∈ A := by simp [A]
  constructor
  · rw [B,card_erase_of_mem i,fourteen_size.1]
  have h := remove graph i
  rw [fourteen_size.2,deg,show near graph A 12 = (hood 12).erase 9 from erased _ _,
    show #((hood 12).erase 9)=2 by decide] at h
  have v := Nat.add_left_cancel (h.trans (by decide : 23 = 2+21))
  convert v using 3
  ext z
  simp [B]

theorem boundary : Limit graph 4 3 ∧ ¬ Limit graph 15 (2*15-5) := by
  refine ⟨cap,fun h => ?_⟩
  have a := h univ (by simp)
  rw [size] at a
  exact (by decide : ¬26 ≤ 2*15-5) a

end Order15
#print axioms Order15.cap
#print axioms Order15.size
#print axioms Order15.fourteen_size
#print axioms Order15.thirteen_size
#print axioms Order15.boundary
end Bounds667.Moore
