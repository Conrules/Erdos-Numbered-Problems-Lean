import ErdosGraph3.CubeFibresNorm

/-!
# Counting the level sets

The zero circle has just the origin. The other circles
all have equal size, and so each has q+1 points.
-/

noncomputable section
namespace Bounds576
open Finset SimpleGraph Bounds567.Cube
open scoped Classical

variable {F : Type*} [Field F] {x y u v a b c d z : F}

variable [Fintype F]

lemma circle_origin (h : ¬ IsSquare (-1:F)) : #(circle (0:F)) = 1 := by
  refine card_eq_one.mpr ⟨(0,0),?_⟩
  ext x
  rw [on_circle,mem_singleton]
  constructor
  · intro e
    obtain ⟨u,v⟩ := norm_zero h e
    exact Prod.ext u v
  rintro rfl
  simp [norm]

lemma circle_total (F : Type*) [Field F] [Fintype F] :
    ∑ x : F, #(circle x) = (Fintype.card F)^2 := by
  have t := sum_card_fiberwise_eq_card_filter (univ : Finset (F × F))
    (univ : Finset F) norm
  simpa [circle,Fintype.card_prod,sq] using t

lemma circle_size (h : ¬ IsSquare (-1:F))
    (rep : ∀ t : F, ∃ a b, a^2+b^2 = t) (p : c ≠ 0) :
    #(circle c) = Fintype.card F + 1 := by
  have e := circle_total F
  rw [← sum_erase_add _ _ (mem_univ (0:F)),circle_origin h] at e
  have t : ∑ x ∈ univ.erase (0:F), #(circle x) =
      (Fintype.card F-1)*#(circle c) := by
    rw [sum_const_nat (m := #(circle c)),card_erase_of_mem (mem_univ _),card_univ]
    exact fun _ r => le_antisymm (compare_circle rep (mem_erase.mp r).1 p)
      (compare_circle rep p (mem_erase.mp r).1)
  rw [t] at e
  have z : Fintype.card F-1+1 = Fintype.card F := by have := Fintype.card_pos (α := F); omega
  have v : 0 < Fintype.card F-1 := by have := Fintype.one_lt_card (α := F); omega
  apply Nat.eq_of_mul_eq_mul_left v
  have g := congrArg (fun n => n*Fintype.card F) z
  linarith only [e,z,g]

#print axioms circle_origin
#print axioms circle_total
#print axioms circle_size
end Bounds576
