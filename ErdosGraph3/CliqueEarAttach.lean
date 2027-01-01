import ErdosGraph3.CliqueEarAlign

/-!
# Attaching the two new vertices to an embedded core

The host clique contains the ends of the path. The
internal vertices occupy the given edge outside it.
-/

noncomputable section
namespace Bounds545.Ear
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W} {b₀ : Bool}


lemma Tie.attach (h : Tie G A B b₀ x y r₁ r₂) (d : Disjoint A B)
    (i : X ⊆ S) (c : C.IsClique (X : Set W)) (s : #A ≤ #X)
    (j : v₁ ∈ X) (k : v₂ ∈ X) (l : v₁ = v₂ ↔ b₀ = true)
    (u : p₁ ∈ S \ X) (v : p₂ ∈ S \ X) (a : C.Adj v₁ p₁)
    (b : C.Adj v₂ p₂) (q : C.Adj p₁ p₂) :
    Lands G (insert x (insert y A)) C S := by
  obtain ⟨e,t,m,f⟩ := endpoints G c s h.root h.endpt j k (h.kind.trans l.symm)
  have o : C.IsClique (↑({p₁,p₂} : Finset W) : Set W) := by
    rw [coe_insert,coe_singleton]
    exact (show C.IsClique ({p₂} : Set W) by simp).insert
      (by intro z w _; rw [Set.mem_singleton_iff] at w; rwa [w])
  obtain ⟨e',t',m',f'⟩ := endpoints (A := {x,y}) G o (by rw [card_pair q.ne];exact card_le_two)
    (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
    (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
    (iff_of_false h.diff q.ne)
  have z : {x,y} ⊆ B := insert_subset h.left (singleton_subset_iff.mpr h.right)
  have w : {p₁,p₂} ⊆ S \ X := insert_subset u (singleton_subset_iff.mpr v)
  rw [show insert x (insert y A) = A ∪ {x,y} by ext; simp]
  apply t.join t' (d.mono_right z) (sdiff_disjoint.symm.mono_right w) i (w.trans sdiff_subset)
  intro r g z' z'' edge
  rcases mem_insert.mp z'' with rfl|k'
  · rw [h.head _ g edge.symm,m,m']
    exact a
  obtain rfl := mem_singleton.mp k'
  rw [h.foot _ g edge.symm,f,f']
  exact b

#print axioms Tie.attach
end Bounds545.Ear
