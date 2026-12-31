import ErdosGraph3.ConfigVolumeLower

/-!
# Realizing the exact balanced lower bound

Use an auxiliary grid with enough slots per part, then relabel
only the selected region. This attains the balanced product
on n vertices even when r does not divide n.
-/

noncomputable section
namespace Bounds1157.Volume
open Finset Filter Bounds1158 Bounds1157.Sample
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n q r s t u v : ℕ} {ε δ C : ℝ}
  {ι : Fin r × Fin q ↪ V} {D : Fin r → Finset (Fin q)} {U : Finset V}

lemma monotone (p : 0 < r) (h : u ≤ v) : volume r u ≤ volume r v := by
  obtain ⟨f,_,s,i⟩ := shape p u
  rw [← i]
  exact upper p f (s.le.trans h)

lemma realize (p : 0 < r) (g : v/r+1 ≤ q) (ι : Fin r × Fin q ↪ V) :
    ∃ D, #(region ι D) = v ∧ #(grid ι D) = volume r v := by
  obtain ⟨f,b,e,l⟩ := shape p v
  have i (x : Fin r) : ∃ D : Finset (Fin q), #D = f x := by
    obtain ⟨D,_,u⟩ := exists_subset_card_eq
      (show f x ≤ #(univ : Finset (Fin q)) by simpa using (b x).trans g)
    exact ⟨D,u⟩
  choose D w using i
  refine ⟨D,?_,?_⟩
  · simp only [region_size,w,e]
  · simp only [grid_size,w,l]

lemma grid_avoid (p : 0 < r) (j : volume r v < s)
    (ι : Fin r × Fin q ↪ V) (D : Fin r → Finset (Fin q)) :
    Avoid (grid ι D) v s := by
  intro F b e
  by_contra! i
  have a : F ⊆ (grid ι D).filter (· ⊆ ground F) := fun _ m => mem_filter.mpr ⟨b m,member m⟩
  exact j.not_ge (e.ge.trans ((card_le_card a).trans
    ((capacity p ι D _).trans (monotone p i))))

lemma all_support (ι : Fin r × Fin q ↪ V) (D : Fin r → Finset (Fin q)) :
    ground (grid ι D) ⊆ region ι D := by
  intro x m
  obtain ⟨e,i,l⟩ := mem_biUnion.mp m
  exact support i l

theorem balanced_lower (p : 0 < r) (j : volume r v < s) (n : ℕ) :
    volume r n ≤ ex n r v s := by
  let ι := Function.Embedding.refl (Fin r × Fin (n/r+1))
  obtain ⟨D,e,g⟩ := realize (v := n) p le_rfl ι
  exact g.ge.trans (Links.on_support (uniform_grid ι D) (grid_avoid p j ι D) (all_support ι D) e)

#print axioms monotone
#print axioms realize
#print axioms grid_avoid
#print axioms balanced_lower
end Bounds1157.Volume
