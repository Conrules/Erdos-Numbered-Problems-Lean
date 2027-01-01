import ErdosGraph3.TreeBushBound

/-!
# Counting arbitrary subsets of a full binary tree

Use the depth of the given host in place of the Ramsey bound.
The binomial volume estimate then becomes effective even on very
sparse subsets of a host at the quadratic scale.
-/

noncomputable section
namespace Bounds564
open Finset Bounds86
open scoped Classical

variable {V I : Type} [DecidableEq V] {e : V → V → I} {c : Finset V → Bool}
  {L R S T U X Y : Finset V} {m n h k j a b : ℕ} {f : I → Bool} {z : Bool}

variable {i j d : ℕ} {x y p : V}

open Profile Real

theorem Tree.cover (g : Tree e c n S) (t : T ⊆ S) (a : ¬ Full e c (h+1) T) :
    #T ≤ volume n h := by
  induction g generalizing h T with
  | leaf x =>
    have i := card_le_card t
    rw [card_singleton] at i
    exact i.trans (volume_pos _ _)
  | @join n L R cut left right i j =>
    have l : T ∩ L ∪ T ∩ R = T := by rw [←inter_union_distrib_left,inter_eq_left.mpr t]
    have v : #T = #(T ∩ L)+#(T ∩ R) := by
      rw [←card_union_of_disjoint (cut.sep.mono inter_subset_right inter_subset_right),l]
    have x : ¬ Full e c (h+1) (T ∩ L) := fun u => a (u.mono inter_subset_left)
    have y : ¬ Full e c (h+1) (T ∩ R) := fun u => a (u.mono inter_subset_left)
    have u : ¬ Full e c h (T ∩ L) ∨ ¬ Full e c h (T ∩ R) := by
      apply not_and_or.mp
      rintro ⟨p,q⟩
      apply a
      have r := (cut.restrict (show T ∩ L ⊆ L from inter_subset_right)
        (show T ∩ R ⊆ R from inter_subset_right)).join p q
      rwa [l] at r
    have m := i inter_subset_right x
    have r := j inter_subset_right y
    rw [v]
    cases h with
    | zero =>
      rw [first] at m r ⊢
      rcases u with b|b
      · rw [not_nonempty_iff_eq_empty.mp (fun e => b (.zero _ _ e)),card_empty,zero_add]
        exact r
      rw [not_nonempty_iff_eq_empty.mp (fun e => b (.zero _ _ e)),card_empty,add_zero]
      exact m
    | succ h =>
      rw [volume_add]
      rcases u with b|b
      · rw [add_comm (#(T ∩ L))]
        exact Nat.add_le_add r (i inter_subset_right b)
      exact Nat.add_le_add m (j inter_subset_right b)

theorem Cube.LocalRule.sparse {c : Finset (Cube.Word n) → Bool} {T : Finset (Cube.Word n)}
    (w : Cube.LocalRule c) (g : ¬ Has c T (k+1)) (p : 2 ≤ k) :
    #T ≤ volume n (rank k) :=
  w.tree.cover (subset_univ T) (no_height g p)

#print axioms Tree.cover
#print axioms Cube.LocalRule.sparse
end Bounds564
