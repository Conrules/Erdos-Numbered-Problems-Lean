import ErdosGraph3.SquaresBound
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.Finite.Basic

/-!
# A variable number of nonzero power labels

Use t-th powers as column names. Distinct columns have
distinct names even if the labelling field contains all
t-th roots of unity. The resulting construction is a version
of Füredi's finite-field construction for K₂,ₜ₊₁.
-/

noncomputable section
namespace Bounds766.Powers
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

open Polynomial

structure Labels (F : Type*) [Field F] (r t : ℕ) where
  val : Fin r → F
  nz : ∀ i, val i ≠ 0
  uniq : ∀ ⦃i j⦄, val i ^ t = val j ^ t → i = j

variable {F : Type*} [Field F] {r t : ℕ}

lemma root_bound (z : F) : #(nthRootsFinset t z) ≤ t := by
  rw [nthRootsFinset_def]
  exact (Multiset.toFinset_card_le _).trans (card_nthRoots t z)

lemma many_powers [Fintype F] (ht : 0 < t) :
    Fintype.card F - 1 ≤ #((univ.erase (0:F)).image (fun x => x^t)) * t := by
  let S := univ.erase (0:F)
  let A := S.image (fun x => x^t)
  have f (z : F) (_hz : z ∈ A) : #(S.filter (fun x => x^t = z)) ≤ t := by
    apply le_trans _ (root_bound z)
    apply card_le_card
    intro b hb
    exact (mem_nthRootsFinset ht z).mpr (mem_filter.mp hb).2
  have e : #S = ∑ z ∈ A, #(S.filter (fun x => x^t = z)) :=
    card_eq_sum_card_fiberwise (f := fun x => x^t) (fun _ h => mem_image_of_mem _ h)
  have w : #S = Fintype.card F - 1 := by simp [S]
  rw [← w,e]
  exact (sum_le_sum f).trans_eq (by rw [sum_const, smul_eq_mul])

lemma labels_exist [Fintype F] (ht : 0 < t) (h : t*r < Fintype.card F) : Nonempty (Labels F r t) := by
  let S := univ.erase (0:F)
  let A := S.image (fun x => x^t)
  have w : Fintype.card F - 1 ≤ #A * t := many_powers ht
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card A by
      rw [Fintype.card_fin,Fintype.card_coe]
      apply Nat.le_of_mul_le_mul_right _ ht
      rw [mul_comm r]
      omega)
  have p (a : Fin r) : ∃ x ∈ S, x^t = (i a).val := mem_image.mp (i a).property
  choose f u v using p
  refine ⟨f,fun a => (mem_erase.mp (u a)).1,?_⟩
  intro a b e
  exact i.injective (Subtype.ext ((v a).symm.trans (e.trans (v b))))

def graph (u : Labels F r t) : SimpleGraph (Fin r × F) where
  Adj x y := x ≠ y ∧ (x.2+y.2)^t = (u.val x.1)^t * (u.val y.1)^t
  symm := by
    constructor
    intro x y h
    exact ⟨h.1.symm,by rw [add_comm,mul_comm]; exact h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

#print axioms root_bound
#print axioms many_powers
#print axioms labels_exist
end Bounds766.Powers
