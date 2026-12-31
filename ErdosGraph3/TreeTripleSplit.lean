import ErdosGraph3.TreeTripleCapacity

/-!
# A two-parameter recurrence for the possible tree heights

At each side of a split, prune separately to each pair-test colour.
The heights cover the old side height. The two capacities for one
colour add across the split, so both colour budgets can be divided
into positive pieces.
-/

noncomputable section
namespace Bounds564
open Finset Bounds86
open scoped Classical

variable {V I : Type} [DecidableEq V] {e : V → V → I} {c : Finset V → Bool}
  {L R S T U X Y : Finset V} {m n h k j a b : ℕ} {f : I → Bool} {z : Bool}

variable {p q s t i l : ℕ}

def Fits (e : V → V → I) (c : Finset V → Bool) (h a b : ℕ) : Prop :=
  ∃ S, Tree e c h S ∧ cap c false S ≤ a ∧ cap c true S ≤ b

lemma Fits.pos (g : Fits e c h a b) : 0 < a ∧ 0 < b := by
  obtain ⟨S,w,u,v⟩ := g
  exact ⟨(cap_pos c false w.ne).trans_le u,(cap_pos c true w.ne).trans_le v⟩

def Side (e : V → V → I) (c : Finset V → Bool) (h a b i j : ℕ) : Prop :=
  ∃ p q, p ≤ h ∧ q ≤ h ∧ h ≤ p+q ∧ Fits e c p i b ∧ Fits e c q a j

theorem Fits.split (g : Fits e c (h+1) a b) :
    ∃ i j, 0 < i ∧ i < a ∧ 0 < j ∧ j < b ∧
      Side e c h a b i j ∧ Side e c h a b (a-i) (b-j) := by
  obtain ⟨S,w,u,v⟩ := g
  cases w with
  | @join _ L R cut left right =>
    obtain ⟨f,l⟩ := cut.left
    obtain ⟨g,r⟩ := cut.right
    obtain ⟨p,q,p',q',pq,⟨X,x,s,i⟩,⟨Y,y,t,j⟩⟩ := left.prune f
    obtain ⟨m,n,m',n',mn,⟨U,d,a',k⟩,⟨W,b',e',o⟩⟩ := right.prune g
    have red := (cap_sum cut.sep l r x d i k).trans u
    have blue := (cap_sum cut.sep l r y b' j o).trans v
    refine ⟨cap c false X,cap c true Y,cap_pos _ _ s.ne,?_,cap_pos _ _ t.ne,?_,?_,?_⟩
    · have := cap_pos c false a'.ne
      omega
    · have := cap_pos c true e'.ne
      omega
    · exact ⟨p,q,p',q',pq,
        ⟨X,s,le_rfl,(cap_mono _ _ (x.trans subset_union_left)).trans v⟩,
        ⟨Y,t,(cap_mono _ _ (y.trans subset_union_left)).trans u,le_rfl⟩⟩
    exact ⟨m,n,m',n',mn,
      ⟨U,a',by omega,(cap_mono _ _ (d.trans subset_union_right)).trans v⟩,
      ⟨W,e',(cap_mono _ _ (b'.trans subset_union_right)).trans u,by omega⟩⟩

#print axioms Fits.split
end Bounds564
