import ErdosGraph3.TriangleInterfaceOrientation

/-!
# A common out-neighbour for every pair

Among five doubled labels choose a pair. In the absence
of a common out-neighbour each of the other three labels
would have a miss involving only it and one of the pair.
-/

noncomputable section
namespace Bounds544.Interface
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {X A B D I J M : Finset V} {Y P Q T U : Finset W}
  {a b c d e x y z i j k : V} {u v w r s : W} {R : V → V → Prop} {F : Finset V → Finset W}

structure Directions (G : SimpleGraph V) (D : Finset V) (R : V → V → Prop) : Prop where
  ne : ∀ ⦃x y⦄, R x y → x ≠ y
  edge : ∀ ⦃x y⦄, G.Adj x y → R x y
  double : ∀ ⦃x y⦄, R x y → R y x → G.Adj x y
  total : ∀ ⦃x y⦄, x ∈ D → y ∈ D → x ≠ y → R x y ∨ R y x
  common : ∀ ⦃x y⦄, x ∈ D → y ∈ D → x ≠ y → ∃ z ∈ D, R x z ∧ R y z

variable (h : Rule G X H Y F)
include h

lemma Rule.misses (p : x ∈ doubles F X) (q : y ∈ doubles F X) (a : x ∉ A)
    (b : y ∈ A) (t : ¬points G F x y) : Outside G X F A y := by
  obtain ⟨_,u,_,v,s,k⟩ := h.reverse p q (fun e => a (e.symm ▸ b)) t
  refine ⟨v,s,{x,y},two (original p) (original q) u.2,by simp,k,?_⟩
  intro z j w
  exact mem_singleton.mp ((mem_insert.mp w).resolve_left (fun e => a (e ▸ j)))

theorem Rule.directions (l : D ⊆ doubles F X) (n : #D = 5) :
    Directions G D (points G F) := by
  refine ⟨fun _ _ i => i.1,fun _ _ e => ⟨e.ne,Or.inl e⟩,
    fun _ _ i j => both i j,?_,?_⟩
  · intro x y i j e
    exact or_iff_not_imp_left.mpr fun b => (h.reverse (l i) (l j) e b).1
  intro x y i j e
  by_contra! a
  let A := D \ {x,y}
  have z : #A ≤ 2 := by
    refine h.outside (D := A) (fun _ b => original (l (mem_sdiff.mp b).1)) ?_
    intro r p
    have v := (mem_sdiff.mp p).1
    by_cases t : points G F x r
    · exact h.misses (l j) (l v) (by simp [A]) p (a r v t)
    exact h.misses (l i) (l v) (by simp [A]) p t
  have w := card_sdiff_add_card_eq_card
    (show ({x,y} : Finset V) ⊆ D from insert_subset i (singleton_subset_iff.mpr j))
  rw [card_pair e] at w
  unfold A at z
  omega

#print axioms Rule.misses
#print axioms Rule.directions
end Bounds544.Interface
