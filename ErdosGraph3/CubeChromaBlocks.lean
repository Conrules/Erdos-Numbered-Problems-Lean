import ErdosGraph3.CubeChromaFour

/-!
# A complete square stays in one block

For distinct blocks, the outer coloring reverses at least one
of the opposite pairs. For equal blocks, the inner rule sees
its own square in a single choice of color.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Chroma

open Bounds86.Shape Bounds86.Dense

variable {m n : ℕ} {f : Rules (Fin m)} {e : Fin n ≃ Fin 4 × Fin m}
  {i j : Fin m} {a c : Fin 4} {x : Finset (Fin n)} {b u v : ℝ}

theorem four_other (e : Fin n ≃ Fin 4 × Fin m) (f : Rules (Fin m)) :
    other (four e f) = four e (other f) := by
  funext z x
  obtain ⟨⟨a,i⟩,rfl⟩ := e.symm.surjective z
  rw [other,four_eval,four_eval,pick,pick]
  split <;> simp [other]

theorem parallel (h : a ≠ c)
    (v : twin (four e f) (e.symm (a,i)) (e.symm (c,j)) x = 1) :
    a = label (state e x) ↔ a = label (state e x + Dense.step c) := by
  rw [twin_iff,four_eval,four_eval,state_move,group_outside e h,pick,pick] at v
  split_ifs at v <;> simp_all only [other_one] <;> tauto

theorem cross (h : a ≠ c) :
    ¬both (four e f) (e.symm (a,i)) (e.symm (c,j)) x := by
  intro w
  rcases cross_step (state e x) a c h with t|t
  · exact t (parallel h w.1)
  exact t (parallel h.symm w.2)

theorem within (e : Fin n ≃ Fin 4 × Fin m) (f : Rules (Fin m)) (a : Fin 4)
    (i j : Fin m) (x : Finset (Fin n)) :
    both (four e f) (e.symm (a,i)) (e.symm (a,j)) x ↔
      both (pick f a (label (state e x))) i j (groupWord e a x) := by
  simp only [both,twin_iff,four_eval,state_move,group_inside,pick_move]

theorem reindex (e : Fin n ≃ Fin 4 × Fin m) (F : Fin n → ℝ) :
    ∑ z, F z = ∑ a, ∑ i, F (e.symm (a,i)) := by
  rw [← Equiv.sum_comp e.symm F,Fintype.sum_prod_type]

theorem four_height (e : Fin n ≃ Fin 4 × Fin m) (f : Rules (Fin m)) (x : Finset (Fin n)) :
    height (four e f) x =
      ∑ a, height (pick f a (label (state e x))) (groupWord e a x) := by
  rw [height,reindex e]
  simp only [four_eval,height]

theorem four_row (e : Fin n ≃ Fin 4 × Fin m) (f : Rules (Fin m))
    (a : Fin 4) (i : Fin m) (x : Finset (Fin n)) :
    ∑ z, ind (both (four e f) (e.symm (a,i)) z x) =
      ∑ j, ind (both (pick f a (label (state e x))) i j (groupWord e a x)) := by
  rw [reindex e,sum_eq_single_of_mem a (mem_univ _)]
  · simp only [within]
  intro c _ h
  exact sum_eq_zero fun _ _ => if_neg (cross h.symm)

theorem four_tally (e : Fin n ≃ Fin 4 × Fin m) (f : Rules (Fin m)) (x : Finset (Fin n)) :
    tally (four e f) x =
      ∑ a, tally (pick f a (label (state e x))) (groupWord e a x) := by
  rw [tally,reindex e]
  simp only [four_row,tally]

theorem one_block (a : Fin 4) (u v : ℝ) :
    ∑ i, (if i = a then v else u) = 3*u+v := by
  have e (i : Fin 4) : (if i = a then v else u) = (if i = a then v-u else 0) + u := by
    by_cases h : i = a <;> simp [h]
  simp only [e,sum_add_distrib,sum_ite_eq',mem_univ,if_true,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin]
  push_cast
  ring

end Chroma

#print axioms Chroma.four_other
#print axioms Chroma.cross
#print axioms Chroma.four_height
#print axioms Chroma.four_tally
#print axioms Chroma.one_block
end Bounds86
