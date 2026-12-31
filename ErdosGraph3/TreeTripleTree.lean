import ErdosGraph3.HyperRamseyBase
import Mathlib.Data.Finset.Union

/-!
# A tree model for constructions in Erdős 564

Leaves carry a two-colouring of triples. At a split, every crossing
pair has the same label. A crossing triple is coloured by a function
of the label of its internal pair. The functions can vary separately
at every node and on either side. Labels need not be levels.
-/

noncomputable section
namespace Bounds564
open Finset Bounds86
open scoped Classical

variable {V I : Type} [DecidableEq V] {e : V → V → I} {c : Finset V → Bool}
  {L R S T U X Y : Finset V} {m n h k j a b : ℕ} {f : I → Bool} {z : Bool}

def Cross (e : V → V → I) (c : Finset V → Bool) (f : I → Bool) (S T : Finset V) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ u ∈ T, c {x,y,u} = f (e x y)

structure Fork (e : V → V → I) (c : Finset V → Bool) (L R : Finset V) : Prop where
  sep : Disjoint L R
  label : ∃ i, ∀ x ∈ L, ∀ y ∈ R, e x y = i ∧ e y x = i
  left : ∃ f, Cross e c f L R
  right : ∃ f, Cross e c f R L

inductive Tree (e : V → V → I) (c : Finset V → Bool) : ℕ → Finset V → Prop
  | leaf (x : V) : Tree e c 0 {x}
  | join {h : ℕ} {L R : Finset V} (cut : Fork e c L R)
      (left : Tree e c h L) (right : Tree e c h R) : Tree e c (h+1) (L ∪ R)

lemma Cross.restrict (g : Cross e c f S T) (x : X ⊆ S) (y : Y ⊆ T) : Cross e c f X Y :=
  fun u i v j d w l => g u (x i) v (x j) d w (y l)

lemma Fork.restrict (g : Fork e c L R) (x : X ⊆ L) (y : Y ⊆ R) : Fork e c X Y := by
  obtain ⟨i,u⟩ := g.label
  obtain ⟨f,w⟩ := g.left
  obtain ⟨q,v⟩ := g.right
  exact ⟨g.sep.mono x y,⟨i,fun _ a _ b => u _ (x a) _ (y b)⟩,
    ⟨f,w.restrict x y⟩,⟨q,v.restrict y x⟩⟩

theorem Tree.size (t : Tree e c h S) : #S = 2^h := by
  induction t with
  | leaf x => simp
  | join g _ _ i j => rw [card_union_of_disjoint g.sep,i,j,pow_succ,mul_two]

lemma Tree.ne (t : Tree e c h S) : S.Nonempty := card_pos.mp (by rw [t.size]; exact Nat.pow_pos (by decide))

theorem Tree.trim (t : Tree e c h S) (w : j ≤ h) : ∃ U ⊆ S, Tree e c j U := by
  induction t with
  | leaf x =>
    rw [show j = 0 by omega]
    exact ⟨_,Subset.rfl,.leaf x⟩
  | @join h L R cut l r i _ =>
    rcases eq_or_lt_of_le w with v|v
    · subst j
      exact ⟨_,Subset.rfl,.join cut l r⟩
    obtain ⟨U,u,g⟩ := i (Nat.le_of_lt_succ v)
    exact ⟨U,u.trans subset_union_left,g⟩

#print axioms Tree.size
#print axioms Tree.trim
end Bounds564
