import ErdosGraph3.InducedPairsEligible

/-!
# Choosing sites with separate frequency and size bounds

Split the frequency cap from the bound on the size of an
individual designated neighbourhood in the greedy argument.
-/

noncomputable section
namespace Bounds614.Series
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

open Bounds667.Growth (branch branch_head branch_sub branch_tail branch_step assemble fan_size)
variable {o : V} {W R : Finset V}
open Bounds614.Balls (region zone reaches zone_sub full_degree advance route
  fill unchanged join_back users use_iff light)

open Balls (Separate)
variable {P : V → Finset V}

theorem pick (h : ∀ x ∈ C, #(P x) ≤ d)
    (t : (b*d+1)*l ≤ #A) (a : A ⊆ light C P b) :
    ∃ O ⊆ A, #O = l ∧ Separate C P O := by
  induction l generalizing A with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp [Separate]⟩
  | succ l ih =>
    rw [mul_add,mul_one] at t
    obtain ⟨u,i⟩ := card_pos.mp (show 0 < #A by omega)
    let B := insert u ((users C P u).biUnion P)
    have g := (mem_filter.mp (a i)).2
    have e : #B ≤ b*d+1 := by
      refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact (card_biUnion_le_card_mul _ _ d fun x j =>
        h x (use_iff.mp j).1).trans (Nat.mul_le_mul_right d g)
    have m := card_le_card (inter_subset_right (s₁:=A) (s₂:=B))
    have k := card_sdiff_add_card_inter A B
    obtain ⟨D,b,c,f⟩ := ih (A:=A \ B) (by omega) (sdiff_subset.trans a)
    have w : u ∉ D := fun r => (mem_sdiff.mp (b r)).2 (mem_insert_self _ _)
    have r : ∀ x ∈ C, u ∈ P x → ∀ y ∈ P x, y ∉ D := by
      intro x j p y q o
      exact (mem_sdiff.mp (b o)).2 (mem_insert_of_mem (mem_biUnion.mpr
        ⟨x,use_iff.mpr ⟨j,p⟩,q⟩))
    refine ⟨insert u D,insert_subset i (b.trans sdiff_subset),
      (card_insert_of_notMem w).trans (by rw [c]),?_⟩
    intro x j y p z q v v'
    rcases mem_insert.mp v with rfl|v1 <;> rcases mem_insert.mp v' with rfl|v2
    · rfl
    · exact (r x j p z q v2).elim
    · exact (r x j q y p v1).elim
    exact f x j y p z q v1 v2


#print axioms pick
end Bounds614.Series
