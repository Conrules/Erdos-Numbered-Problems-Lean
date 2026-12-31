import ErdosGraph3.TreeTripleTree

/-!
# Pruning to a pair colour

A pruning is a full binary subtree of a given height with a
constant test value on the labels of all pairs of leaves.
-/

noncomputable section
namespace Bounds564
open Finset Bounds86
open scoped Classical

variable {V I : Type} [DecidableEq V] {e : V → V → I} {c : Finset V → Bool}
  {L R S T U X Y : Finset V} {m n h k j a b : ℕ} {f : I → Bool} {z : Bool}

variable {i : I} {p q s t : ℕ}

def Pairs (e : V → V → I) (f : I → Bool) (z : Bool) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f (e x y) = z

def Slice (e : V → V → I) (c : Finset V → Bool) (S : Finset V)
    (f : I → Bool) (z : Bool) (h : ℕ) :=
  ∃ U ⊆ S, Tree e c h U ∧ Pairs e f z U

lemma Slice.lower (g : Slice e c S f z h) (w : j ≤ h) : Slice e c S f z j := by
  obtain ⟨X,u,t,p⟩ := g
  obtain ⟨Y,v,a⟩ := t.trim w
  exact ⟨Y,v.trans u,a,fun _ i _ j => p _ (v i) _ (v j)⟩

lemma Slice.enlarge (g : Slice e c S f z h) (w : S ⊆ T) : Slice e c T f z h := by
  obtain ⟨U,u,t,p⟩ := g
  exact ⟨U,u.trans w,t,p⟩

lemma Slice.either (u : Slice e c L f z p) (v : Slice e c R f z q) :
    Slice e c (L ∪ R) f z (max p q) := by
  rcases le_total p q with h|h
  · rw [max_eq_right h]
    exact v.enlarge subset_union_right
  rw [max_eq_left h]
  exact u.enlarge subset_union_left

lemma Slice.join (g : Fork e c L R)
    (w : ∀ x ∈ L, ∀ y ∈ R, e x y = i ∧ e y x = i) (b : f i = z)
    (u : Slice e c L f z p) (v : Slice e c R f z q) :
    Slice e c (L ∪ R) f z (min p q+1) := by
  obtain ⟨X,x,h,a⟩ := u.lower (min_le_left p q)
  obtain ⟨Y,y,l,d⟩ := v.lower (min_le_right p q)
  refine ⟨X ∪ Y,union_subset_union x y,.join (g.restrict x y) h l,?_⟩
  intro r j s k t
  rcases mem_union.mp j with j|j <;> rcases mem_union.mp k with k|k
  · exact a r j s k t
  · rw [(w r (x j) s (y k)).1,b]
  · rw [(w s (x k) r (y j)).2,b]
  exact d r j s k t

#print axioms Slice.join
end Bounds564
