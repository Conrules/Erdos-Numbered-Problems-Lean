import ErdosGraph3.RootedBase

/-!
# Embedding part of a pattern into a reservoir

Use maps defined on the whole domain, requiring
injectivity and edge preservation only on the placed
vertices. No decidability assumptions on adjacency
are needed.
-/

noncomputable section
namespace Bounds545.Forest
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {k m n f a b d h r t N : ℕ} {e : V → W}

structure Places (G : SimpleGraph V) (D : Finset V) (C : SimpleGraph W)
    (S : Finset W) (e : V → W) : Prop where
  maps : ∀ x ∈ D, e x ∈ S
  inj : Set.InjOn e (D : Set V)
  edges : ∀ x ∈ D, ∀ y ∈ D, G.Adj x y → C.Adj (e x) (e y)

def Lands (G : SimpleGraph V) (D : Finset V) (C : SimpleGraph W) (S : Finset W) :=
  ∃ e : V → W, Places G D C S e

lemma Places.mono (g : Places G D C S e) (u : P ⊆ D) (j : S ⊆ T) : Places G P C T e :=
  ⟨fun x i => j (g.maps x (u i)),fun _ i _ l => g.inj (u i) (u l),
    fun x i y l => g.edges x (u i) y (u l)⟩

lemma Lands.mono (g : Lands G D C S) (u : P ⊆ D) (j : S ⊆ T) : Lands G P C T := by
  obtain ⟨e,t⟩ := g
  exact ⟨e,t.mono u j⟩

lemma Lands.copy [Fintype V] (g : Lands G univ C S) : G ⊑ C := by
  obtain ⟨e,h⟩ := g
  exact ⟨⟨⟨e,fun {x y} => h.edges x (mem_univ _) y (mem_univ _)⟩,
    fun {_ _} => h.inj (mem_univ _) (mem_univ _)⟩⟩

lemma Lands.of_clique [Nonempty W] (G : SimpleGraph V) (u : T ⊆ S)
    (p : C.IsClique (T : Set W)) (l : #D ≤ #T) : Lands G D C S := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card D ≤ Fintype.card T by simpa)
  let e (x : V) := if i : x ∈ D then (f ⟨x,i⟩).val else Classical.arbitrary W
  have h (x : V) (i : x ∈ D) : e x ∈ T := by
    rw [show e x = (f ⟨x,i⟩).val from dif_pos i]
    exact (f ⟨x,i⟩).property
  have j : Set.InjOn e (D : Set V) := by
    intro x i y t w
    simp only [e,dif_pos (show x ∈ D from i),dif_pos (show y ∈ D from t)] at w
    exact congrArg (fun z : D => z.val) (f.injective (Subtype.ext w))
  exact ⟨e,fun x i => u (h x i),j,fun x i y t g =>
    p (h x i) (h y t) (fun a => g.ne (j i t a))⟩

#print axioms Places.mono
#print axioms Lands.mono
#print axioms Lands.copy
#print axioms Lands.of_clique
end Bounds545.Forest
