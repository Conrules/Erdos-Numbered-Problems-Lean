import ErdosGraph3.TreeTripleOrdered

/-!
# Nonuniform binary trees and their restrictions

Allow different depths on the two sides of every fork. This
includes the restriction of a full tree to an arbitrary nonempty
set of leaves, without any assumption on the density of the set.
-/

noncomputable section
namespace Bounds564
open Finset Bounds86
open scoped Classical

variable {V I : Type} [DecidableEq V] {e : V → V → I} {c : Finset V → Bool}
  {L R S T U X Y : Finset V} {m n h k j a b : ℕ} {f : I → Bool} {z : Bool}

variable {i j d : ℕ} {x y p : V}

inductive Bush (e : V → V → I) (c : Finset V → Bool) : Finset V → Prop
  | leaf (x : V) : Bush e c {x}
  | join {L R : Finset V} (cut : Fork e c L R)
      (left : Bush e c L) (right : Bush e c R) : Bush e c (L ∪ R)

lemma Bush.ne (g : Bush e c S) : S.Nonempty := by
  induction g with
  | leaf x => exact singleton_nonempty x
  | join _ _ _ l _ => exact l.mono subset_union_left

theorem Tree.bush (g : Tree e c h S) : Bush e c S := by
  induction g with
  | leaf x => exact .leaf x
  | join cut _ _ l r => exact .join cut l r

lemma Fork.symm (g : Fork e c L R) : Fork e c R L := by
  obtain ⟨i,t⟩ := g.label
  exact ⟨g.sep.symm,⟨i,fun x u y v => (t y v x u).symm⟩,g.right,g.left⟩

theorem Bush.restrict (g : Bush e c S) (u : T ⊆ S) (v : T.Nonempty) : Bush e c T := by
  induction g generalizing T with
  | leaf x =>
    have h : T = {x} := eq_of_subset_of_card_le u (by rw [card_singleton]; exact card_pos.mpr v)
    rw [h]
    exact .leaf x
  | @join L R cut _ _ i j =>
    have w : T ∩ L ∪ T ∩ R = T := by
      rw [←inter_union_distrib_left,inter_eq_left.mpr u]
    rcases (T ∩ L).eq_empty_or_nonempty with a|a
    · rw [a,empty_union] at w
      exact j ((inter_eq_left.mp w)) v
    rcases (T ∩ R).eq_empty_or_nonempty with b|b
    · rw [b,union_empty] at w
      exact i ((inter_eq_left.mp w)) v
    rw [←w]
    exact .join (cut.restrict inter_subset_right inter_subset_right)
      (i inter_subset_right a) (j inter_subset_right b)

#print axioms Tree.bush
#print axioms Bush.restrict
end Bounds564
