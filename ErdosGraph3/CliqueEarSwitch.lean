import ErdosGraph3.CliqueEarLast

/-!
# Switching one member of a clique

If all outside neighbourhoods coincide, swap a core
vertex with a common neighbour. The removed vertex
and another common neighbour give the forbidden ear.
-/

noncomputable section
namespace Bounds545.Ear
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W} {b₀ : Bool}


def Blocked (C : SimpleGraph W) (S : Finset W) (n : ℕ) (same : Bool) :=
  ∀ Y ⊆ S, C.IsClique (Y : Set W) → n ≤ #Y → Dry C S Y same

lemma Failure.blocked (u : Failure n G A B C S b₀) (p : Plenty C S (#A+#B)) :
    Blocked C S #A b₀ := fun _ => u.dry p

theorem switch (h : Blocked C S #X false) (i : X ⊆ S)
    (c : C.IsClique (X : Set W)) (m : 3 ≤ #X)
    (p : ∀ x ∈ X, #X-1 ≤ #(pool C S X x)) : ¬Limited Cᶜ S (#X-1) := by
  intro q
  obtain ⟨x,j⟩ := card_pos.mp (show 0 < #X by omega)
  obtain ⟨T,s,e⟩ := (h X i c le_rfl).equal j p q
  have a (v : W) (l : v ∈ X) (w : W) (r : w ∈ T) : w ∈ S \ X ∧ C.Adj v w :=
    mem_pool.mp (by rwa [e v l])
  obtain ⟨y,b,z,d,f⟩ := one_lt_card.mp (show 1 < #T by omega)
  obtain ⟨u,t⟩ := mem_sdiff.mp (a x j y b).1
  obtain ⟨v,w⟩ := mem_sdiff.mp (a x j z d).1
  have l : C.IsClique (↑(X.erase x) : Set W) :=
    fun _ k _ r => c (mem_erase.mp k).2 (mem_erase.mp r).2
  have r := extend l (v := y) (fun v k => (a v (mem_erase.mp k).2 y b).2.symm)
  have o := card_erase_add_one j
  have g := h (insert y (X.erase x)) (insert_subset u ((erase_subset _ _).trans i)) r
    (by rw [card_insert_of_notMem (by simp [t]),o])
  obtain ⟨v₁,k,v₂,n,ne⟩ := one_lt_card.mp (show 1 < #(X.erase x) by omega)
  have s₁ : x ∉ insert y (X.erase x) := by simp [show x ≠ y from fun k => t (k ▸ j)]
  have s₂ : z ∉ insert y (X.erase x) := by simp [w,f.symm]
  exact g _ (mem_insert_of_mem k) _ (mem_insert_of_mem n)
    (iff_of_false ne (by decide)) x (mem_sdiff.mpr ⟨i j,s₁⟩) z (mem_sdiff.mpr ⟨v,s₂⟩)
    (c (mem_erase.mp k).2 j (mem_erase.mp k).1)
    (a v₂ (mem_erase.mp n).2 z d).2 (a x j z d).2

#print axioms Failure.blocked
#print axioms switch
end Bounds545.Ear
