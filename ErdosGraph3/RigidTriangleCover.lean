import ErdosGraph3.RigidTriangleCritical

/-!
# A family of minimum transversals

Delete the unique clique X. The outside neighbours of
each x in X form a blue (n−1)-clique meeting every other
such clique. No smaller set meets all these cliques.
-/

noncomputable section
namespace Bounds545.Rigid
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest Bounds545.Ear Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y Z F D' Q' : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ q s : W}
  {i k m n f a b d r t N : ℕ} {e : V → W} {b₀ : Bool}


def Cover (C : SimpleGraph W) (T : Finset W) (n : ℕ) (Y : Finset W) : Prop :=
  ∀ Z ⊆ T, Cᶜ.IsClique (Z : Set W) → #Z = n-1 → ∃ y ∈ Z, y ∈ Y

structure Transversal (C : SimpleGraph W) (T : Finset W) (n : ℕ)
    (Y : Finset W) : Prop where
  sub : Y ⊆ T
  clique : Cᶜ.IsClique (Y : Set W)
  size : #Y = n-1
  meets : Cover C T n Y

variable (h : State C S n)
include h

theorem State.transversal (i : v ∈ low C S n) :
    Transversal C (S \ low C S n) n (Ear.pool C S (low C S n) v) := by
  have l : low C S n ⊆ S := filter_subset _ _
  obtain ⟨c,s,_⟩ := h.lock l h.red h.exact_card i
  refine ⟨fun _ j => (Ear.mem_pool.mp j).1,c,s,?_⟩
  intro Z j k b
  obtain ⟨y,r,t⟩ := h.hit (l i) (j.trans sdiff_subset) k b
    (fun u => (mem_sdiff.mp (j u)).2 i)
  exact ⟨y,r,Ear.mem_pool.mpr ⟨j r,t⟩⟩

lemma State.outside_size :
    #(S \ low C S n) = R n (n-1) + n-2 := by
  have a := h.big
  have f := h.exact_card
  obtain ⟨v,i⟩ := card_pos.mp (show 0 < #(low C S n) by omega)
  have e := (h.off_diagonal i).2
  have b := h.exact_order
  have t := card_sdiff_add_card_eq_card (show low C S n ⊆ S from filter_subset _ _)
  omega

theorem State.minimum (w : Cover C (S \ low C S n) n Y) : n-1 ≤ #Y := by
  by_contra! e
  let T := S \ low C S n
  have p := h.big
  have b : #T = R n (n-1) + n-2 := h.outside_size
  have a := card_sdiff_add_card_inter T Y
  have l := card_le_card (inter_subset_right : T ∩ Y ⊆ Y)
  have i : R (n-1) n ≤ #(T \ Y) := by
    rw [exchange (by omega : 1 ≤ n-1) (by omega : 1 ≤ n)]
    omega
  obtain ⟨Z,j,c,k⟩ := Bridge.red (by omega) (by omega) i
    (C := Cᶜ) (by rw [compl_compl];exact h.rest.restrict sdiff_subset)
  obtain ⟨y,o,v⟩ := w Z (j.trans sdiff_subset) c k
  exact (mem_sdiff.mp (j o)).2 v

#print axioms State.transversal
#print axioms State.outside_size
#print axioms State.minimum
end Bounds545.Rigid
