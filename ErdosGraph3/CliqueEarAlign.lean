import ErdosGraph3.CliqueEarBase

/-!
# Aligning the two ends of an ear

Two swaps suffice to prescribe the images of two points
of an embedding. This includes the case when the two
points are the same.
-/

noncomputable section
namespace Bounds545.Ear
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W} {b₀ : Bool}


lemma align {U Z : Type} (j : U ↪ Z) (a b : U) (u v : Z) (h : a = b ↔ u = v) :
    ∃ f : U ↪ Z, f a = u ∧ f b = v := by
  let k := j.trans (Equiv.swap (j a) u).toEmbedding
  have t : k a = u := Equiv.swap_apply_left _ _
  by_cases e : a = b
  · exact ⟨k,t,by rw [←e,t,h.mp e]⟩
  refine ⟨k.trans (Equiv.swap (k b) v).toEmbedding,?_,Equiv.swap_apply_left _ _⟩
  change Equiv.swap (k b) v (k a) = u
  rw [Equiv.swap_apply_of_ne_of_ne (k.injective.ne e)
    (by rw [t];exact mt h.mpr e),t]

lemma endpoints (G : SimpleGraph V) (c : C.IsClique (X : Set W))
    (w : #A ≤ #X) (i : r₁ ∈ A) (j : r₂ ∈ A)
    (l : v₁ ∈ X) (k : v₂ ∈ X) (o : r₁ = r₂ ↔ v₁ = v₂) :
    ∃ e, Places G A C X e ∧ e r₁ = v₁ ∧ e r₂ = v₂ := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card A ≤ Fintype.card X by simpa)
  obtain ⟨g,a,b⟩ := align f ⟨r₁,i⟩ ⟨r₂,j⟩ ⟨v₁,l⟩ ⟨v₂,k⟩ (by simpa using o)
  let e (x : V) := if t : x ∈ A then (g ⟨x,t⟩).val else v₁
  have y (x : V) (t : x ∈ A) : e x = (g ⟨x,t⟩).val := dif_pos t
  have m (x : V) (t : x ∈ A) : e x ∈ X := by rw [y _ t]; exact (g ⟨x,t⟩).property
  have u : Set.InjOn e (A : Set V) := by
    intro x s z t h
    rw [y _ s,y _ t] at h
    exact congrArg (fun x : A => x.val) (g.injective (Subtype.ext h))
  exact ⟨e,⟨m,u,fun x s z t r => c (m x s) (m z t) (fun h => r.ne (u s t h))⟩,
    by rw [y _ i,a],by rw [y _ j,b]⟩

#print axioms align
#print axioms endpoints
end Bounds545.Ear
