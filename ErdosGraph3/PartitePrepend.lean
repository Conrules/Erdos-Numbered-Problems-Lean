import ErdosGraph3.PartiteCommon

/-!
# Adding a part from a common link

Every old vertex occurs on some transversal and lies
outside the new part. Thus an embedding in a common link
extends to an embedding with one more part.
-/

noncomputable section
namespace Bounds1158
open Finset Filter Bounds1157 Bounds1157.Links
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n r s t u v : ℕ} {ε δ C : ℝ}


def prepend (g : Fin r ↪ V) (f : Fin t × Fin r ↪ V)
    (d : ∀ x y, g x ≠ f y) : Fin (t+1) × Fin r ↪ V where
  toFun z := Fin.cases (g z.2) (fun i => f (i,z.2)) z.1
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cases_zero,
      Fin.cases_succ] at h
    · rw [g.injective h]
    · exact (d _ _ h).elim
    · exact (d _ _ h.symm).elim
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (f.injective h)
      rfl

lemma new_part (g : Fin r ↪ V) (f : Fin t × Fin r ↪ V)
    (d : ∀ x y, g x ≠ f y) (z : Fin (t+1) → Fin r) :
    transversal (prepend g f d) z =
      insert (g (z 0)) (transversal f (fun i => z i.succ)) := by
  ext x
  constructor
  · intro b
    obtain ⟨i,_,rfl⟩ := mem_image.mp b
    cases i using Fin.cases with
    | zero => exact mem_insert_self _ _
    | succ i => exact mem_insert.mpr (.inr (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
  · intro b
    rcases mem_insert.mp b with h|h
    · subst x
      exact mem_image.mpr ⟨0,mem_univ _,rfl⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨i.succ,mem_univ _,rfl⟩

theorem extend_box [Fintype V] {D : Finset V} (i : #D = r)
    (m : ContainsBox (common H t D) t r) : ContainsBox H (t+1) r := by
  obtain ⟨f,h⟩ := m
  let j := Fintype.equivFinOfCardEq (show Fintype.card D = r by simpa using i)
  let g := j.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ D))
  have b (x) : g x ∈ D := (j.symm x).property
  have d : ∀ x y, g x ≠ f y := by
    rintro x ⟨k,l⟩ u
    have v := (in_common (h (fun _ => l)) (b x)).1
    rw [u] at v
    exact v (mem_image.mpr ⟨k,mem_univ _,rfl⟩)
  refine ⟨prepend g f d,fun z => ?_⟩
  rw [new_part]
  exact (in_common (h _) (b _)).2

#print axioms new_part
#print axioms extend_box
end Bounds1158
