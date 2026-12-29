import ErdosGraph3.CubeMosaicLayout

/-!
# Counting inside the four components

The degree and square sums separate into four contributions.
In every mixed square, an opposite pair has distinct colors.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Mosaic

open Bounds86.Chroma Bounds86.Shape Bounds86.Dense

variable {m : Fin 4 → ℕ} {n : ℕ} {e : Layout n m} {f : Parts m}
  {a c : Fin 4} {x : Finset (Fin n)} {b u v : ℝ}

theorem opposite (e : Layout n m) (f : Parts m) :
    other (assemble e f) = assemble e (fun a => other (f a)) := by
  funext z x
  obtain ⟨⟨a,i⟩,rfl⟩ := e.symm.surjective z
  rw [other,output,output,pick,pick]
  split <;> simp [other]

theorem paired {i : Fin (m a)} {j : Fin (m c)} (h : a ≠ c)
    (v : twin (assemble e f) (e.symm ⟨a,i⟩) (e.symm ⟨c,j⟩) x = 1) :
    a = label (color e x) ↔ a = label (color e x + Dense.step c) := by
  rw [twin_iff,output,output,color_move,outside e h,pick,pick] at v
  split_ifs at v <;> simp_all only [other_one] <;> tauto

theorem mixed {i : Fin (m a)} {j : Fin (m c)} (h : a ≠ c) :
    ¬both (assemble e f) (e.symm ⟨a,i⟩) (e.symm ⟨c,j⟩) x := by
  intro w
  rcases cross_step (color e x) a c h with t|t
  · exact t (paired h w.1)
  exact t (paired h.symm w.2)

theorem same (e : Layout n m) (f : Parts m) (a : Fin 4)
    (i j : Fin (m a)) (x : Finset (Fin n)) :
    both (assemble e f) (e.symm ⟨a,i⟩) (e.symm ⟨a,j⟩) x ↔
      both (pick (f a) a (label (color e x))) i j (word e a x) := by
  simp only [both,twin_iff,output,color_move,inside,pick_move]

theorem split_sum (e : Layout n m) (F : Fin n → ℝ) :
    ∑ z, F z = ∑ a, ∑ i, F (e.symm ⟨a,i⟩) := by
  rw [← Equiv.sum_comp e.symm F,Fintype.sum_sigma]

theorem height_sum (e : Layout n m) (f : Parts m) (x : Finset (Fin n)) :
    height (assemble e f) x =
      ∑ a, height (pick (f a) a (label (color e x))) (word e a x) := by
  rw [height,split_sum e]
  simp only [output,height]

theorem row_sum (e : Layout n m) (f : Parts m) (a : Fin 4) (i : Fin (m a)) (x : Finset (Fin n)) :
    ∑ z, ind (both (assemble e f) (e.symm ⟨a,i⟩) z x) =
      ∑ j, ind (both (pick (f a) a (label (color e x))) i j (word e a x)) := by
  rw [split_sum e,sum_eq_single_of_mem a (mem_univ _)]
  · simp only [same]
  intro c _ h
  exact sum_eq_zero fun _ _ => if_neg (mixed h.symm)

theorem tally_sum (e : Layout n m) (f : Parts m) (x : Finset (Fin n)) :
    tally (assemble e f) x =
      ∑ a, tally (pick (f a) a (label (color e x))) (word e a x) := by
  rw [tally,split_sum e]
  simp only [row_sum,tally]

end Mosaic

#print axioms Mosaic.opposite
#print axioms Mosaic.mixed
#print axioms Mosaic.height_sum
#print axioms Mosaic.tally_sum
end Bounds86
