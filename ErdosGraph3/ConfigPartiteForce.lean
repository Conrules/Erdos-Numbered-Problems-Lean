import ErdosGraph3.ConfigPartiteClasses

/-!
# At capacity every possible transversal occurs

If the retained family contains B(r,v) edges on v points,
all local choices must occur. Selecting floor(v/r) points
from every class gives a balanced box in the original family.
-/

noncomputable section
namespace Bounds1157.Partite
open Finset Filter Bounds1158 Bounds1157.Volume
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n q r s t u v : ℕ} {ε δ C : ℝ}
  {U : Finset V} {χ : V → Fin r} {L : Fin r → Finset V} {g : Fin r → ℕ}

lemma inside (p : ∀ i, q ≤ #(classes χ U i)) (l : cross (classes χ U) ⊆ H) :
    ∃ ι : Fin r × Fin q ↪ V,
      (∀ i j, χ (ι (i,j)) = i) ∧ ∀ z, transversal ι z ∈ H := by
  have f (i : Fin r) : Nonempty (Fin q ↪ ↥(classes χ U i)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using p i)
  let t := fun i => Classical.choice (f i)
  let g (x : Fin r × Fin q) : V := (t x.1 x.2).val
  have j (i : Fin r) (b : Fin q) : χ (g (i,b)) = i :=
    (mem_filter.mp (t i b).property).2
  have inj : Function.Injective g := by
    rintro ⟨i,a⟩ ⟨k,b⟩ e
    have s := (j i a).symm.trans ((congrArg χ e).trans (j k b))
    subst k
    exact Prod.ext rfl ((t i).injective (Subtype.ext e))
  refine ⟨⟨g,inj⟩,j,fun z => l ?_⟩
  exact mem_image.mpr ⟨fun i => (t i (z i)).val,
    Fintype.mem_piFinset.mpr (fun i => (t i (z i)).property),rfl⟩

theorem labelled (p : 0 < r) (w : 0 < v/r) (u : Uniform H r)
    (b : Contains (rainbow χ H) v (volume r v)) :
    ∃ ι : Fin r × Fin (v/r) ↪ V,
      (∀ i j, χ (ι (i,j)) = i) ∧ ∀ z, transversal ι z ∈ H := by
  obtain ⟨U,e,l⟩ := b
  have t := (class_sum χ U).trans e
  have g := local_cross u χ U
  have k := cross_le (classes χ U)
  have j := l.trans ((card_le_card g).trans k)
  have y := minimum_size p w (fun i => #(classes χ U i)) t.le j
  have a := Volume.upper p (fun i => #(classes χ U i)) t.le
  have z := eq_of_subset_of_card_le g (k.trans (a.trans l))
  apply inside y
  rw [← z]
  exact (filter_subset _ _).trans (filter_subset _ _)

theorem force (p : 0 < r) (w : 0 < v/r) (u : Uniform H r)
    (b : Contains (rainbow χ H) v (volume r v)) : ContainsBox H r (v/r) := by
  obtain ⟨ι,_,g⟩ := labelled p w u b
  exact ⟨ι,g⟩

#print axioms inside
#print axioms labelled
#print axioms force
end Bounds1157.Partite
