import ErdosGraph3.TreeTriplePrune

/-!
# Combining monochromatic triple sets

On a mixed triple it is enough to know that the internal pair
passes its side's test. There is no restriction on the singleton
other than its membership on the opposite side.
-/

noncomputable section
namespace Bounds564
open Finset Bounds86
open scoped Classical

variable {V I : Type} [DecidableEq V] {e : V → V → I} {c : Finset V → Bool}
  {L R S T U X Y : Finset V} {m n h k j a b : ℕ} {f : I → Bool} {z : Bool}

def Mixed (c : Finset V → Bool) (z : Bool) (S T : Finset V) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ u ∈ T, c {x,y,u} = z

lemma Cross.mixed (h : Cross e c f S T) (p : Pairs e f z X) (s : X ⊆ S) (t : Y ⊆ T) :
    Mixed c z X Y := fun x i y j d u l =>
  (h x (s i) y (s j) d u (t l)).trans (p x i y j d)

theorem glue (u : MonoOn 3 c X z) (v : MonoOn 3 c Y z)
    (g : Mixed c z X Y) (l : Mixed c z Y X) : MonoOn 3 c (X ∪ Y) z := by
  intro E t h
  obtain ⟨x,y,w,i,j,k,rfl⟩ := card_eq_three.mp h
  have a := mem_union.mp (t (show x ∈ ({x,y,w} : Finset V) by simp))
  have b := mem_union.mp (t (show y ∈ ({x,y,w} : Finset V) by simp))
  have d := mem_union.mp (t (show w ∈ ({x,y,w} : Finset V) by simp))
  rcases a with a|a <;> rcases b with b|b <;> rcases d with d|d
  · exact u _ (insert_subset a (insert_subset b (singleton_subset_iff.mpr d))) h
  · exact g x a y b i w d
  · rw [pair_comm y w]
    exact g x a w d j y b
  · rw [insert_comm x y,pair_comm x w]
    exact l y b w d k x a
  · rw [insert_comm x y,pair_comm x w]
    exact g y b w d k x a
  · rw [pair_comm y w]
    exact l x a w d j y b
  · exact l x a y b i w d
  exact v _ (insert_subset a (insert_subset b (singleton_subset_iff.mpr d))) h

#print axioms glue
end Bounds564
