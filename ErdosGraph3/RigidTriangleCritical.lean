import ErdosGraph3.RigidTriangleOutside

/-!
# Two simultaneous Ramsey-critical restrictions

Deleting any vertex of the unique clique gives an
(n,n)-critical graph. Its blue neighbourhood gives an
(n,n−1)-critical graph. This also forces equality in
the one-sided Ramsey increment.
-/

noncomputable section
namespace Bounds545.Rigid
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest Bounds545.Ear Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y Z F D' Q' : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ q s : W}
  {i k m n f a b d r t N : ℕ} {e : V → W} {b₀ : Bool}


variable (h : State C S n)
include h

lemma State.erase (i : v ∈ low C S n) : Avoid C (S.erase v) (n-1) (n-1) := by
  refine ⟨?_,h.blue.restrict (erase_subset _ _)⟩
  by_contra! l
  obtain ⟨X,j,c,k⟩ := block l
  have p := h.big
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at k
  have b := h.unique (j.trans (erase_subset _ _)) c k
  exact notMem_erase _ _ (j (by rwa [b]))

lemma State.exact_order : #S = RamseyGaps.diag n := by
  have p := h.big
  obtain ⟨v,i⟩ := card_pos.mp (show 0 < #(low C S n) by rw [h.exact_card];omega)
  have t := (h.erase i).small
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at t
  have a := card_erase_add_one (mem_filter.mp i).1
  exact Nat.le_antisymm (by unfold RamseyGaps.diag;omega) h.size

lemma State.neighbourhood (i : v ∈ low C S n) :
    Avoid C (near Cᶜ S v) (n-1) (n-2) := by
  have p := h.big
  refine ⟨(h.erase i).1.restrict (fun _ j =>
    mem_erase.mpr ⟨(mem_near.mp j).2.ne',(mem_near.mp j).1⟩),?_⟩
  have b : Limited Cᶜ S (n-2+1) := by rw [show n-2+1 = n-1 by omega];exact h.blue
  exact b.drop (fun _ j => (mem_near.mp j).1) (mem_filter.mp i).1 (fun _ j => (mem_near.mp j).2)

theorem State.off_diagonal (i : v ∈ low C S n) :
    #(near Cᶜ S v) + 1 = R n (n-1) ∧ RamseyGaps.diag n = R n (n-1)+(2*n-2) := by
  have p := h.big
  have t := (h.neighbourhood i).small
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n),show n-2+1 = n-1 by omega] at t
  have a := complement C S v
  have b := (h.separator (mem_filter.mp i).1).mp i
  have := h.exact_order
  have := Ear.power (by omega : 5 ≤ n)
  omega

#print axioms State.erase
#print axioms State.exact_order
#print axioms State.neighbourhood
#print axioms State.off_diagonal
end Bounds545.Rigid
