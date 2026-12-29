import ErdosGraph3.SquaresBound
import Mathlib.Data.ZMod.Basic

/-!
# A finite field construction at six vertices and eight edges

Use r columns, labelled by nonzero elements with distinct
squares, and all q field elements as rows. This is a version
of the finite field method for excluding K₂,₃. The ability
to vary the column count will be used between field orders.
-/

noncomputable section
namespace Bounds766.FieldGraph
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

structure Labels (F : Type*) [Field F] (r : ℕ) where
  val : Fin r → F
  nz : ∀ i, val i ≠ 0
  uniq : ∀ ⦃i j⦄, val i ^ 2 = val j ^ 2 → i = j

variable {F : Type*} [Field F] {r : ℕ}

lemma many_squares [Fintype F] :
    Fintype.card F - 1 ≤ #((univ.erase (0:F)).image (fun x => x^2)) * 2 := by
  let S := univ.erase (0:F)
  let A := S.image (fun x => x^2)
  have f (z : F) (hz : z ∈ A) : #(S.filter (fun x => x^2 = z)) ≤ 2 := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    refine (card_le_card (t := {a,-a}) ?_).trans ((card_insert_le _ _).trans (by simp))
    intro b hb
    rw [mem_insert,mem_singleton]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (mem_filter.mp hb).2
  have e : #S = ∑ z ∈ A, #(S.filter (fun x => x^2 = z)) :=
    card_eq_sum_card_fiberwise (f := fun x => x^2) (fun _ h => mem_image_of_mem _ h)
  have w : #S = Fintype.card F - 1 := by simp [S]
  rw [← w,e]
  exact (sum_le_sum f).trans_eq (by rw [sum_const, smul_eq_mul])

lemma labels_exist [Fintype F] (h : 2*r < Fintype.card F) : Nonempty (Labels F r) := by
  let S := univ.erase (0:F)
  let A := S.image (fun x => x^2)
  have w : Fintype.card F - 1 ≤ #A * 2 := many_squares
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card A by simp only [Fintype.card_fin,Fintype.card_coe]; omega)
  have p (a : Fin r) : ∃ x ∈ S, x^2 = (i a).val := mem_image.mp (i a).property
  choose f u v using p
  refine ⟨f,fun a => (mem_erase.mp (u a)).1,?_⟩
  intro a b e
  exact i.injective (Subtype.ext ((v a).symm.trans (e.trans (v b))))

def graph (u : Labels F r) : SimpleGraph (Fin r × F) where
  Adj x y := x ≠ y ∧ (x.2+y.2)^2 = (u.val x.1)^2 * (u.val y.1)^2
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm,by rw [add_comm,mul_comm]; exact h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

#print axioms many_squares
#print axioms labels_exist
end Bounds766.FieldGraph
