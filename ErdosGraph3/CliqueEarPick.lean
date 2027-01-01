import ErdosGraph3.CliqueEarPools

/-!
# Choosing neighbours to form an opposite clique

Choose one fresh vertex per root. The absence of an
ear makes all these vertices pairwise adjacent in the
opposite colour. The same conclusion in the triangle
case uses just one root.
-/

noncomputable section
namespace Bounds545.Ear
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W} {b₀ : Bool}


lemma extend (c : C.IsClique (T : Set W)) (p : ∀ z ∈ T, C.Adj v z) :
    C.IsClique (↑(insert v T) : Set W) := by
  rw [coe_insert]
  exact c.insert fun z i _ => p z i

theorem Dry.pick (h : Dry C S X false) (m : Y ⊆ X)
    (l : ∀ v ∈ Y, #Y ≤ #(pool C S X v)) :
    ∃ T, Reps C S X Y T ∧ Cᶜ.IsClique (T : Set W) ∧ #T = #Y := by
  induction Y using Finset.induction_on with
  | empty => exact ⟨∅,by simp [Reps],by simp,by simp⟩
  | @insert x Y a ih =>
    have u : Y ⊆ X := (subset_insert _ _).trans m
    have i : x ∈ X := m (mem_insert_self _ _)
    have w := card_insert_of_notMem a
    obtain ⟨T,b,k,s⟩ := ih u (fun v j => (by omega : #Y ≤ #(insert x Y)).trans
      (l v (mem_insert_of_mem j)))
    have q := l x (mem_insert_self _ _)
    have t : ¬pool C S X x ⊆ T := fun v => by have := card_le_card v; omega
    obtain ⟨y,z,f⟩ := not_subset.mp t
    refine ⟨insert y T,?_,extend k (b.more h u i a z f),?_⟩
    · intro v j
      rcases mem_insert.mp j with rfl|j
      · exact ⟨x,mem_insert_self _ _,z⟩
      obtain ⟨r,o,p⟩ := b v j
      exact ⟨r,mem_insert_of_mem o,p⟩
    rw [card_insert_of_notMem f,w,s]

theorem Dry.smaller (h : Dry C S X b₀) (b : k ≤ #X) (t : 0 < k)
    (l : ∀ v ∈ X, k ≤ #(pool C S X v)) : ¬Limited Cᶜ S (k-1) := by
  intro q
  cases b₀ with
  | true =>
    obtain ⟨v,i⟩ := card_pos.mp (show 0 < #X by omega)
    have := q (sub_pool _ _ _ _) (h.triangle i)
    have := l v i
    omega
  | false =>
    obtain ⟨Y,i,a⟩ := exists_subset_card_eq b
    obtain ⟨T,j,c,s⟩ := h.pick i (fun v z => a.le.trans (l v (i z)))
    have := q j.sub c
    omega

#print axioms extend
#print axioms Dry.pick
#print axioms Dry.smaller
end Bounds545.Ear
