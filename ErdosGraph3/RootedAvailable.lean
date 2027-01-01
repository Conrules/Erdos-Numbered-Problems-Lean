import ErdosGraph3.RootedGrow

/-!
# Reserving space for a free forest

Repeatedly remove a small closed neighbourhood. Either
the remaining graph has enough minimum degree for the
forest, or the chosen vertices form an opposite clique.
-/

noncomputable section
namespace Bounds545.Forest
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {k m n f a b d h r t N : ℕ} {e : V → W}

lemma Plenty.find (h : Limited Cᶜ S m) (a : (m+1)*k ≤ #S) :
    ∃ T ⊆ S, Plenty C T k := by
  induction m generalizing S with
  | zero =>
    have l := h.empty
    rw [l,card_empty] at a
    exact ⟨S,Subset.rfl,by simp_all [Plenty]⟩
  | succ m ih =>
    by_cases t : Plenty C S k
    · exact ⟨S,Subset.rfl,t⟩
    have v : k ≤ #S := (Nat.le_mul_of_pos_left _ (by omega : 0 < m+1+1)).trans a
    unfold Plenty at t
    push Not at t
    obtain ⟨x,i,l⟩ := t v
    have c := complement C S x
    have b : near Cᶜ S x ⊆ S := fun _ l => (mem_near.mp l).1
    rw [add_mul (m+1) 1,one_mul] at a
    obtain ⟨T,u,w⟩ := ih (h.drop b i (fun _ e => (mem_near.mp e).2)) (by omega)
    exact ⟨T,u.trans b,w⟩

lemma detached [Nonempty W] (g : Grows G ∅ Q)
    (h : Limited Cᶜ S m) (a : (m+1)*#Q ≤ #S) : Lands G Q C S := by
  obtain ⟨T,t,w⟩ := Plenty.find h a
  have u : Lands G ∅ C T := ⟨fun _ => Classical.arbitrary W,by constructor <;> simp [Set.InjOn]⟩
  have v := g.place (by simp) w (by simp) u
  rw [empty_union] at v
  exact v.mono Subset.rfl t

#print axioms Plenty.find
#print axioms detached
end Bounds545.Forest
