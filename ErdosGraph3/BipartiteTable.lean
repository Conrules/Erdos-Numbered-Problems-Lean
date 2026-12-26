import ErdosGraph3.BipartiteSums
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# From symmetric generalized Hadamard matrices to Ramsey colourings

Let H have entries in a finite additive abelian group K.
Suppose H is symmetric, and in the difference of any two
distinct rows each element occurs at most r times. On pairs
(i,x) of a row and a group element, colour edges by
x + y + H(i,j). Two vertices in one fibre have no common
neighbour in any single colour. For different fibres, a
common neighbour determines a solution in the corresponding
row difference, and each solution gives at most one neighbour.

The resulting bound uses the exact complete-graph labelling
and non-induced containment predicates for Erdős 558.
-/

noncomputable section
namespace Bounds558
open SimpleGraph Finset
variable {K I : Type} [AddCommGroup K] [DecidableEq K] [Fintype I]
  {r k N : ℕ} {H : I → I → K}

structure Table (H : I → I → K) (r : ℕ) : Prop where
  symm : ∀ i j, H i j = H j i
  limit : ∀ i j, i ≠ j → ∀ b, #(univ.filter fun u => H i u - H j u = b) ≤ r

def tint (H : I → I → K) (x y : I × K) : K := x.2+y.2+H x.1 y.1

theorem Table.flip (a : Table H r) (x y) : tint H y x = tint H x y := by
  unfold tint
  rw [add_comm y.2,a.symm y.1]

theorem Table.sparse (a : Table H r) {x y : I × K} (ne : x ≠ y)
    (c : K) (w : Fin (r+1) → I × K) (inj : Function.Injective w)
    (l : ∀ j, tint H x (w j) = c) (u : ∀ j, tint H y (w j) = c) : False := by
  have eq (j : Fin (r+1)) : H x.1 (w j).1 - H y.1 (w j).1 = y.2-x.2 := by
    have t := (l j).trans (u j).symm
    unfold tint at t
    rw [add_right_comm x.2,add_right_comm y.2] at t
    have e := add_right_cancel t
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm _ x.2,e,add_comm])
  have f : x.1 ≠ y.1 := by
    intro z
    have e := eq 0
    rw [z,sub_self,eq_comm,sub_eq_zero] at e
    exact ne (Prod.ext z e.symm)
  let S := univ.filter (fun v => H x.1 v - H y.1 v = y.2-x.2)
  let g : Fin (r+1) → ↥S := fun j => ⟨(w j).1,mem_filter.mpr ⟨mem_univ _,eq j⟩⟩
  have ig : Function.Injective g := by
    intro i j e
    have t : (w i).1 = (w j).1 := congrArg Subtype.val e
    have b := (l i).trans (l j).symm
    unfold tint at b
    rw [t] at b
    exact inj (Prod.ext t (add_left_cancel (add_right_cancel b)))
  have v := Fintype.card_le_of_injective g ig
  rw [Fintype.card_fin,Fintype.card_coe] at v
  exact Nat.not_succ_le_self _ (v.trans (a.limit _ _ f _))

variable [Fintype K]

theorem Table.avoid (a : Table H r) (e : Fintype.card K = k)
    (le : N ≤ Fintype.card I * k) : ¬ Forces k 2 (r+1) N := by
  have b : Fintype.card (Fin N) ≤ Fintype.card (I × K) := by
    rw [Fintype.card_fin,Fintype.card_prod,e]
    exact le
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le b
  let lab := Fintype.equivFinOfCardEq e
  let C : TopEdgeLabeling (Fin N) (Fin k) := EdgeLabeling.mk
    (fun x y _ => lab (tint H (f x) (f y))) (fun x y _ => congrArg lab (a.flip _ _))
  have h (i : Fin k) (x y) (z : (C.labelGraph i).Adj x y) :
      tint H (f x) (f y) = lab.symm i := by
    obtain ⟨_,z⟩ := (TopEdgeLabeling.labelGraph_adj _ _).mp z
    exact lab.eq_symm_apply.mpr z
  intro force
  obtain ⟨i,⟨g⟩⟩ := force C
  have ne : f (g (.inl 0)) ≠ f (g (.inl 1)) :=
    f.injective.ne (g.injective.ne (fun e => (by decide : (0:Fin 2) ≠ 1) (Sum.inl.inj e)))
  apply a.sparse ne (lab.symm i) (fun j => f (g (.inr j)))
  · exact fun _ _ b => Sum.inr.inj (g.injective (f.injective b))
  · exact fun j => h i _ _ (g.toHom.map_rel' (by simp [completeBipartiteGraph]))
  · exact fun j => h i _ _ (g.toHom.map_rel' (by simp [completeBipartiteGraph]))

theorem Table.lower (a : Table H r) (e : Fintype.card K = k)
    (f : Forces k 2 (r+1) N) : Fintype.card I * k + 1 ≤ N :=
  Nat.lt_of_not_ge fun le => a.avoid e le f

#print axioms Table.lower
end Bounds558
