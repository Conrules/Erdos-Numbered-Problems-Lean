import ErdosGraph3.CliqueEarPools

/-!
# Removing the first root of an ear

When a pattern is missing, the ordinary forest obtained
by dropping the first root is missing from any individual
neighbourhood. This also holds for an attached triangle.
-/

noncomputable section
namespace Bounds545.Ear
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W} {b₀ : Bool}


lemma Failure.next (h : Failure n G A B C S b₀) (u : v ∈ S) :
    ∃ D : Finset V, #D = #A-1 ∧ Miss n G D B C (near C S v) := by
  obtain ⟨y,j,q⟩ := h.toModel.remove
  have w := card_erase_add_one j
  have i := h.size
  have a : near C S v ⊆ S := filter_subset _ _
  refine ⟨A.erase y,by omega,q,by omega,?_,h.other.restrict a⟩
  rintro ⟨e,k⟩
  apply h.absent
  rw [show A ∪ B = insert y (A.erase y ∪ B) by rw [←insert_union,insert_erase j]]
  apply Lands.insert k _ _ a u
  · exact fun x f _ => (mem_near.mp (k.maps x f)).2
  · simp [show y ∉ B from fun l => disjoint_left.mp h.apart j l]
  exact fun l => C.irrefl (mem_near.mp l).2

def High (C : SimpleGraph W) (S : Finset W) (k : ℕ) :=
  ∀ v ∈ S, 2*k-2 < #(ball C S v)

lemma Failure.plenty (h : Failure n G A B C S b₀) (w : reserve n i ≤ #S)
    (p : High C S #A) : Plenty C S (#A+#B) := by
  have a := h.small
  have l := (reserve_room i h.size (by omega : #B < #A)).trans w
  exact ⟨by omega,fun v b => by have := p v b; omega⟩

lemma High.large (p : High C S #X) (i : X ⊆ S) :
    ∀ v ∈ X, #X-1 ≤ #(pool C S X v) := by
  intro v j
  have := ball_bound C S j
  have := p v (i j)
  omega

#print axioms Failure.next
#print axioms Failure.plenty
#print axioms High.large
end Bounds545.Ear
