import ErdosGraph3.TriangleInterfaceMatching

/-!
# At most two labels with outside witnesses

Choose one missed point on each label of D. If every missed
contact uses no other label from D, none of these labels can
be recovered. Thus the chosen points form a clique.
-/

noncomputable section
namespace Bounds544.Interface
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {X A B D I J M : Finset V} {Y P Q T U : Finset W}
  {a b c d e x y z i j k : V} {u v w r s : W} {F : Finset V → Finset W}

def Fails (F : Finset V → Finset W) (A : Finset V) (x : V) : Prop :=
  x ∈ A ∧ ∃ w ∈ cell F x, w ∉ F A

def Outside (G : SimpleGraph V) (X : Finset V) (F : Finset V → Finset W)
    (D : Finset V) (x : V) : Prop :=
  ∃ w ∈ cell F x, ∃ A, Legal G X A ∧ x ∈ A ∧ w ∉ F A ∧
    ∀ y ∈ D, y ∈ A → y = x

variable (h : Rule G X H Y F)
include h

theorem Rule.outside (p : D ⊆ X) (q : ∀ x ∈ D, Outside G X F D x) : #D ≤ 2 := by
  rcases D.eq_empty_or_nonempty with e|⟨x,j⟩
  · rw [e];simp
  obtain ⟨w,_⟩ := q x j
  let _ : Nonempty W := ⟨w⟩
  unfold Outside at q
  choose! f g r using q
  have inj : Set.InjOn f D := fun a i b k e =>
    h.identify (p i) (p k) (g a i) (e.symm ▸ g b k)
  rw [← card_image_of_injOn inj]
  refine h.empty (image_subset_iff.mpr (fun a i => h.cell_sub (p i) (g a i))) ?_
  intro y i z
  obtain ⟨v,m,t⟩ := z {y} (one _ i) (mem_singleton_self _)
  obtain ⟨a,l,rfl⟩ := mem_image.mp t
  have h₁ := h.identify i (p l) m (g a l)
  subst a
  obtain ⟨A,k,j,s,u⟩ := r y l
  obtain ⟨v,b,t⟩ := z A k j
  obtain ⟨c,d,rfl⟩ := mem_image.mp t
  exact (s ((u c d (h.cell_sep (p d) k (g c d) b)) ▸ b)).elim

#print axioms Rule.outside
end Bounds544.Interface
