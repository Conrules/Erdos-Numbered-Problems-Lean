import ErdosGraph3.ChromaStableColour
import ErdosGraph3.ChromaStableExtract

/-!
# Reinserting exceptional vertices

The exceptional set can be coloured injectively with a
separate palette. If the whole set is not k-colourable,
the near equality argument on the rest forces a clique.
-/

noncomputable section
namespace Bounds87.Stable
open Finset SimpleGraph Bounds627 RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B U X Y J : Finset V}
  {x y : V} {k p n m t c d D r b a i j q z M h : ℕ}

lemma restore (u : Paint G T p) (e : T ⊆ S) (l : p + #S ≤ k + #T) :
    Paint G S k := by
  have c := card_sdiff_add_card_eq_card e
  obtain ⟨f,i,g⟩ := u
  obtain ⟨w,a,v⟩ := distinct_paint G (S \ T)
  refine ⟨fun x => if x ∈ T then f x else p+w x,?_,?_⟩
  · intro x r
    by_cases j : x ∈ T
    · simp only [if_pos j]
      have := i x j
      omega
    simp only [if_neg j]
    have := a x (mem_sdiff.mpr ⟨r,j⟩)
    omega
  intro x r y s t
  by_cases j : x ∈ T <;> by_cases m : y ∈ T
  · simpa only [if_pos j,if_pos m] using g x j y m t
  · simp only [if_pos j,if_neg m]
    have := i x j
    omega
  · simp only [if_neg j,if_pos m]
    have := i y m
    omega
  · simp only [if_neg j,if_neg m,ne_eq,add_right_inj]
    exact v _ (mem_sdiff.mpr ⟨r,j⟩) _ (mem_sdiff.mpr ⟨s,m⟩) t

theorem force_clique [Fintype V] (u : ¬ Paint G S k)
    (e : T ⊆ S) (c : #S ≤ #T+h)
    (l : Low G T D) (a : Limited Gᶜ T r) (n : r*D ≤ #T+b)
    (x : (r+1)*b < D) (z : r*b+h ≤ k) :
    k < G.cliqueNum + h := by
  by_contra! v
  have t : Limited G T (k-h) := fun _ _ g => g.card_le_cliqueNum.trans (by omega)
  exact u (restore (colour l a n x (by omega) t) e (by omega))

#print axioms restore
#print axioms force_clique
end Bounds87.Stable
