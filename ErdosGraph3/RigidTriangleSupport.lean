import ErdosGraph3.RigidTriangleState

/-!
# The red clique support

Every vertex of every red n-clique has closed red degree
2n−1. Its n−1 outside neighbours form a blue clique. Each
blue clique of size n−1 sees all remaining vertices in red.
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

lemma State.forced : Has C S n := by
  have := h.big
  exact Bridge.red (by omega : 1 ≤ n) (by omega : 1 ≤ n) h.size h.blue

lemma State.lock (i : X ⊆ S) (c : C.IsClique (X : Set W)) (k : #X = n) (j : v ∈ X) :
    Cᶜ.IsClique (↑(Ear.pool C S X v) : Set W) ∧ #(Ear.pool C S X v) = n-1 ∧
      #(ball C S v) = 2*n-1 := by
  have a := (h.dry X i c k.ge).triangle j
  have b := h.blue (sub_pool _ _ _ _) a
  have := ball_bound C S j
  have := h.high _ (i j)
  have := h.big
  exact ⟨a,by omega,by omega⟩

lemma State.support (i : X ⊆ S) (c : C.IsClique (X : Set W)) (k : #X = n) :
    X ⊆ low C S n := by
  intro v j
  have a := (h.lock i c k j).2.2
  have b := h.wide.2
  have := h.big
  exact mem_filter.mpr ⟨i j,by omega⟩

lemma State.rest : Limited C (S \ low C S n) (n-1) := by
  by_contra! u
  obtain ⟨X,i,c,k⟩ := block u
  have p := h.big
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at k
  obtain ⟨v,j⟩ := card_pos.mp (show 0 < #X by omega)
  exact (mem_sdiff.mp (i j)).2 (h.support (i.trans sdiff_subset) c k j)

lemma State.hit (i : v ∈ S) (j : Y ⊆ S) (c : Cᶜ.IsClique (Y : Set W))
    (k : #Y = n-1) (l : v ∉ Y) : ∃ y ∈ Y, C.Adj v y := by
  by_contra! w
  have a := Ear.extend c (v := v) (fun y r => ⟨fun e => l (e.symm ▸ r),w _ r⟩)
  have b := h.blue (insert_subset i j) a
  rw [card_insert_of_notMem l] at b
  omega

lemma State.outside :
    ∃ Y ⊆ S \ low C S n, Cᶜ.IsClique (Y : Set W) ∧ #Y = n-1 := by
  have p := h.big
  have i : low C S n ⊆ S := filter_subset _ _
  have b := h.dry.max (by omega) i h.red
  have l := card_sdiff_add_card_eq_card i
  have w := (Ear.power (by omega : 5 ≤ n)).trans h.size
  rw [exchange (by omega : 1 ≤ n) (by omega : 1 ≤ n-1)] at w
  exact Bridge.red (by omega) (by omega : 1 ≤ n) (by omega) (by rw [compl_compl];exact h.rest)

#print axioms State.forced
#print axioms State.lock
#print axioms State.support
#print axioms State.rest
#print axioms State.hit
#print axioms State.outside
end Bounds545.Rigid
