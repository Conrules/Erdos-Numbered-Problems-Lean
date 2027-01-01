import ErdosGraph3.BurrTailThin

/-!
# Removing one thin clique

Every opposite clique of size less than n outside the
chosen n-clique extends by one vertex. If the opposite
colour is thin too, the new clique of size n would itself
have an extension by two edges.
-/

noncomputable section
namespace Bounds545.Bridge
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z : V} {v w : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W}


lemma Thin.raise (h : Thin C S n) (i : X ⊆ S) (c : C.IsClique (X : Set W))
    (s : #X = n) (j : T ⊆ S \ X) (a : Cᶜ.IsClique (T : Set W)) (b : #T < n) :
    ∃ x ∈ X, x ∉ T ∧ Cᶜ.IsClique (↑(insert x T) : Set W) := by
  obtain ⟨x,y,f⟩ := h.cross i c s j Subset.rfl (b.trans_eq s.symm)
  refine ⟨x,y,fun z => Cᶜ.irrefl (f x z),?_⟩
  rw [coe_insert]
  exact a.insert fun q v _ => f q v

lemma Thin.drop (h : Thin C S n) (i : X ⊆ S) (c : C.IsClique (X : Set W))
    (s : #X = n) (l : Limited Cᶜ S (b+1)) (q : b+1 < n) :
    Limited Cᶜ (S \ X) b := by
  intro T j a
  obtain ⟨x,y,f,g⟩ := h.raise i c s j a ((l (j.trans sdiff_subset) a).trans_lt q)
  have t := l (insert_subset (i y) (j.trans sdiff_subset)) g
  rwa [card_insert_of_notMem f,Nat.succ_le_succ_iff] at t

theorem Thin.twice (h : Thin C S n) (i : X ⊆ S) (c : C.IsClique (X : Set W))
    (s : #X = n) (l : Thin Cᶜ S n) (q : 4 ≤ n) : Limited Cᶜ (S \ X) (n-2) := by
  by_contra t
  obtain ⟨T,j,a,r⟩ := block t
  obtain ⟨x,y,f,g⟩ := h.raise i c s j a (by omega)
  obtain ⟨v,b,w,d,e⟩ := one_lt_card.mp (show 1 < #T by omega)
  have u : {v,w} ⊆ T := insert_subset b (singleton_subset_iff.mpr d)
  have z := card_erase_add_one y
  obtain ⟨p,k,m⟩ := h.cross i c s (u.trans j) (erase_subset x X)
    (card_le_two.trans_lt (by omega))
  obtain ⟨o,r'⟩ := mem_erase.mp k
  have ex : p ∉ insert x T := by
    simp [o,show p ∉ T from fun k => (mem_sdiff.mp (j k)).2 r']
  have t' := l _ (insert_subset (i y) (j.trans sdiff_subset)) g
    (by rw [card_insert_of_notMem f];omega) p (mem_sdiff.mpr ⟨i r',ex⟩)
  exact e (t' v (mem_insert_of_mem b) w (mem_insert_of_mem d)
    (m v (by simp)) (m w (by simp)))

#print axioms Thin.raise
#print axioms Thin.drop
#print axioms Thin.twice
end Bounds545.Bridge
