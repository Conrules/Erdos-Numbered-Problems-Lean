import ErdosGraph3.TreeBushVolume

/-!
# Counting leaves by path length and complete subtree height

If the full tree height is at most h, at least one of the two
branches has full tree height strictly below h. Both branches
consume one unit of path length.
-/

noncomputable section
namespace Bounds564
open Finset Bounds86
open scoped Classical

variable {V I : Type} [DecidableEq V] {e : V → V → I} {c : Finset V → Bool}
  {L R S T U X Y : Finset V} {m n h k j a b : ℕ} {f : I → Bool} {z : Bool}

variable {i j d : ℕ} {x y p : V}

def Full (e : V → V → I) (c : Finset V → Bool) (h : ℕ) (S : Finset V) :=
  ∃ X ⊆ S, Tree e c h X

lemma Full.zero (e : V → V → I) (c : Finset V → Bool) (a : S.Nonempty) :
    Full e c 0 S := by
  obtain ⟨x,i⟩ := a
  exact ⟨{x},singleton_subset_iff.mpr i,.leaf x⟩

lemma Full.mono (g : Full e c h X) (u : X ⊆ S) : Full e c h S := by
  obtain ⟨Y,v,t⟩ := g
  exact ⟨Y,v.trans u,t⟩

lemma Fork.join (cut : Fork e c L R) (u : Full e c h L) (v : Full e c h R) :
    Full e c (h+1) (L ∪ R) := by
  obtain ⟨X,x,j⟩ := u
  obtain ⟨Y,y,t⟩ := v
  exact ⟨X ∪ Y,union_subset_union x y,.join (cut.restrict x y) j t⟩

theorem Bush.count (g : Bush e c S) (s : ¬ Reaches e c (d+1) S)
    (t : ¬ Full e c (h+1) S) : #S ≤ volume d h := by
  induction g generalizing d h with
  | leaf x => rw [card_singleton]; exact volume_pos _ _
  | @join L R cut l r i j =>
    have x : ¬ Reaches e c d L := by
      intro v
      exact s (by rw [union_comm]; exact v.advance cut.symm r.ne)
    have y : ¬ Reaches e c d R := fun v => s (v.advance cut l.ne)
    have w : ¬ Full e c h L ∨ ¬ Full e c h R :=
      not_and_or.mp (fun ⟨u,v⟩ => t (cut.join u v))
    cases d with
    | zero => exact (x (.zero _ _ l.ne)).elim
    | succ d =>
      cases h with
      | zero => exact (t (cut.join (.zero _ _ l.ne) (.zero _ _ r.ne))).elim
      | succ h =>
        rw [volume_add,card_union_of_disjoint cut.sep]
        rcases w with a|a
        · rw [add_comm (#L)]
          exact Nat.add_le_add (j y (fun u => t (u.mono subset_union_right))) (i x a)
        exact Nat.add_le_add (i x (fun u => t (u.mono subset_union_left))) (j y a)

#print axioms Fork.join
#print axioms Bush.count
end Bounds564
