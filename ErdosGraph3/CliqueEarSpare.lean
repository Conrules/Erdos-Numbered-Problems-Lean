import ErdosGraph3.CliqueEarSwitch

/-!
# Two spare outside neighbours

A triangle obstruction limits the opposite cliques
to order n+1. For a path obstruction we will select
two spare vertices in different neighbourhoods.
-/

noncomputable section
namespace Bounds545.Ear
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W} {b₀ : Bool}


lemma spare (h : #T+2 ≤ #U) : ∃ x ∈ U, x ∉ T ∧ ∃ y ∈ U, y ∉ T ∧ x ≠ y := by
  have a := card_sdiff_add_card_inter U T
  have b := card_le_card (inter_subset_right : U ∩ T ⊆ T)
  obtain ⟨x,i,y,j,q⟩ := one_lt_card.mp (show 1 < #(U \ T) by omega)
  exact ⟨x,(mem_sdiff.mp i).1,(mem_sdiff.mp i).2,y,(mem_sdiff.mp j).1,
    (mem_sdiff.mp j).2,q⟩

lemma Blocked.max (h : Blocked C S n true) (p : 0 < n) : Limited C S (n+1) := by
  intro T i c
  by_contra! b
  obtain ⟨U,j,s⟩ := exists_subset_card_eq (show n ≤ #T by omega)
  have w := h U (j.trans i) (fun _ a _ k => c (j a) (j k)) s.ge
  obtain ⟨v,k⟩ := card_pos.mp (show 0 < #U by omega)
  obtain ⟨x,a,l,y,m,r,e⟩ := spare (by omega : #U + 2 ≤ #T)
  exact w v k v k (by simp) _ (mem_sdiff.mpr ⟨i a,l⟩) _ (mem_sdiff.mpr ⟨i m,r⟩)
    (c (j k) a (fun f => l (f ▸ k))) (c (j k) m (fun f => r (f ▸ k))) (c a m e)

#print axioms spare
#print axioms Blocked.max
end Bounds545.Ear
