import ErdosGraph3.ConfigLinkExpand

/-!
# Distinct subedges by Hall’s theorem

The expansion estimate applies to every subfamily. Matching
all edges with distinct u-faces is possible up to and including
the binomial threshold.
-/

noncomputable section
namespace Bounds1157.Links
open Finset Filter Bounds1157.Sample Bounds1178.Single
open scoped Classical

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b d h k m n r s t u v : ℕ} {ε c : ℝ}


structure Projection (H : Finset (Finset V)) (u : ℕ) (T : Finset V → Finset V) : Prop where
  sub : ∀ ⦃e⦄, e ∈ H → T e ⊆ e
  size : ∀ ⦃e⦄, e ∈ H → #(T e) = u
  inj : Set.InjOn T H

theorem matching (q : ∀ F ⊆ H, #F ≤ #(faces F u)) : ∃ T, Projection H u T := by
  let M : H → Finset (Finset V) := fun e => e.val.powersetCard u
  have w : ∀ S : Finset H, #S ≤ #(S.biUnion M) := by
    intro S
    have p : S.image Subtype.val ⊆ H := by
      intro e i
      obtain ⟨f,_,rfl⟩ := mem_image.mp i
      exact f.property
    have z : faces (S.image Subtype.val) u = S.biUnion M := by
      ext f
      simp only [faces,M,mem_biUnion,mem_image]
      constructor
      · rintro ⟨e,⟨i,m,rfl⟩,j⟩
        exact ⟨i,m,j⟩
      · rintro ⟨e,m,i⟩
        exact ⟨_,⟨e,m,rfl⟩,i⟩
    have l := q _ p
    rwa [z,card_image_of_injective _ Subtype.val_injective] at l
  obtain ⟨f,i,j⟩ := (all_card_le_biUnion_card_iff_existsInjective' M).mp w
  let T := fun e => if h : e ∈ H then f ⟨e,h⟩ else ∅
  have c (e) (h : e ∈ H) : T e = f ⟨e,h⟩ := dif_pos h
  have d (e) (h : e ∈ H) : T e ⊆ e ∧ #(T e) = u := by
    rw [c e h]
    exact mem_powersetCard.mp (j ⟨e,h⟩)
  refine ⟨T,fun e h => (d e h).1,fun e h => (d e h).2,?_⟩
  intro e p g m eq
  rw [c e p,c g m] at eq
  exact congrArg Subtype.val (i eq)

theorem assign {A : Finset (Finset (Fin n))} (a : Uniform A r) (b : u ≤ r)
    (q : #A ≤ (r+u).choose r) : ∃ T, Projection A u T := by
  exact matching fun _ p => expansion (a.sub p) b ((card_le_card p).trans q)

#print axioms matching
#print axioms assign
end Bounds1157.Links
