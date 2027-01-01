import ErdosGraph3.CliqueEarPick

/-!
# When the last outside neighbour is already taken

Choose neighbours for all but one of the roots. If no
blue clique can have the full order, the last pool must
equal the set already chosen. Then all pools coincide.
-/

noncomputable section
namespace Bounds545.Ear
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W} {b₀ : Bool}


lemma maxed (c : C.IsClique (T : Set W)) (i : T ⊆ S) (z : Limited C S #T)
    (m : v ∈ S) (h : v ∉ T → ∀ w ∈ T, C.Adj v w) : v ∈ T := by
  by_contra a
  have r := z (insert_subset m i) (extend c (h a))
  rw [card_insert_of_notMem a] at r
  omega

theorem Dry.equal (h : Dry C S X false) (v₀ : v ∈ X)
    (p : ∀ x ∈ X, #X-1 ≤ #(pool C S X x)) (q : Limited Cᶜ S (#X-1)) :
    ∃ T, #T = #X-1 ∧ ∀ x ∈ X, pool C S X x = T := by
  have a := card_erase_add_one v₀
  obtain ⟨T,b,c,s⟩ := h.pick (erase_subset v X) (fun x i =>
    (by omega : #(X.erase v) ≤ #X-1).trans (p _ (mem_erase.mp i).2))
  have t : #T = #X-1 := by omega
  have u : Limited Cᶜ S #T := by rwa [t]
  have j : pool C S X v ⊆ T := by
    intro w i
    exact maxed c b.sub u (sub_pool _ _ _ _ i)
      (b.more h (erase_subset v X) v₀ (notMem_erase _ _) i)
  have e : pool C S X v = T := eq_of_subset_of_card_le j (t.le.trans (p v v₀))
  refine ⟨T,t,fun x l => ?_⟩
  by_cases g : x = v
  · rwa [g]
  refine eq_of_subset_of_card_le ?_ (t.le.trans (p x l))
  intro w i
  refine maxed c b.sub u (sub_pool _ _ _ _ i) ?_
  intro k y o
  exact h.cross l v₀ g i (by rwa [e]) (fun r => k (r.symm ▸ o))

#print axioms maxed
#print axioms Dry.equal
end Bounds545.Ear
