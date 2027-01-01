import ErdosGraph3.RigidSystemsPair
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# The size of a transversal family

Count incidences in the two directions. With maximum
multiplicity two, the support has exactly binom(n,2) points.
-/

noncomputable section
namespace Bounds545.Rigid
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest Bounds545.Ear
open scoped Classical

variable {V W : Type} {C : SimpleGraph W} {G : SimpleGraph V}
  {n d k t : ℕ} {A B : Finset V} {S T X Y Z D P Q : Finset W}
  {v w : W} {x y r : V} {F : Fin n → Finset W}


theorem Family.total (h : Family C T n d F) :
    ∑ v ∈ univ.biUnion F, #(incidence F v) = n * (n-1) := by
  refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun v i => v ∈ F i) (s := univ.biUnion F) (t := univ)).trans ?_
  have b (i : Fin n) : univ.biUnion F ∩ F i = F i :=
    inter_eq_right.mpr (subset_biUnion_of_mem F (mem_univ i))
  simp only [bipartiteBelow,filter_mem_eq_inter,b,(h.sets _).size,
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

theorem Family.volume (h : Family C T n d F) : n * (n-1) ≤ #(univ.biUnion F) * d := by
  rw [← h.total]
  refine (sum_le_sum (g := fun _ => d) ?_).trans (by rw [sum_const,smul_eq_mul])
  intro v a
  obtain ⟨i,_,r⟩ := mem_biUnion.mp a
  exact h.count v ((h.sets i).sub r)

theorem Family.support (h : Family C T n 2 F) : #(univ.biUnion F) = n.choose 2 := by
  have t := h.total
  rw [sum_congr rfl (g := fun _ => 2) (fun _ a => h.exactly_two a),sum_const,
    smul_eq_mul] at t
  rw [Nat.choose_two_right,← t]
  omega

#print axioms Family.total
#print axioms Family.volume
#print axioms Family.support
end Bounds545.Rigid
