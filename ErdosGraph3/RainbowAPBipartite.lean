import ErdosGraph3.RainbowSquareClean

/-!
# Passing from an array to a rainbow graph

Use a single label set containing disjoint row and
column parts. This keeps the graph and its palette on
the original Fin n, even when one part is larger.
-/

noncomputable section
namespace Bounds810.AP
open Finset SimpleGraph
open scoped Classical

variable {V K : Type*} {R : V → V → Prop} {c : V → V → K}
  {x y u v : V} {A B : Finset V} {n : ℕ}

def Bip (R : V → V → Prop) := ∀ ⦃x y z⦄, R x y → R y z → False

def graph (p : Bip R) : SimpleGraph V where
  Adj x y := R x y ∨ R y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ e => e.elim (fun h => p h h) (fun h => p h h)⟩

def hue (R : V → V → Prop) (c : V → V → K) (x y : V) :=
  if R x y then c x y else c y x

lemma hue_fwd (c : V → V → K) (h : R x y) : hue R c x y = c x y := if_pos h

lemma hue_rev (p : Bip R) (c : V → V → K) (h : R x y) : hue R c y x = c x y :=
  if_neg (fun e => p h e)

lemma hue_symm (p : Bip R) (c : V → V → K) (e : (graph p).Adj x y) :
    hue R c x y = hue R c y x := by
  rcases e with h|h
  · rw [hue_fwd c h,hue_rev p c h]
  rw [hue_fwd c h,hue_rev p c h]

lemma four (t : Latin R c) (a : R x y) (b : R u y) (d : R u v) (e : R x v)
    (f : x ≠ u) (g : y ≠ v) :
    Separate (c x y) (c u y) (c u v) (c x v) :=
  ⟨fun h => f (t.col a b h),fun h => f (t.opp a d e b h),fun h => g (t.row a e h),
    fun h => g (t.row b d h),fun h => f (t.opp b e d a h).symm,fun h => f (t.col d e h).symm⟩

theorem rainbow (p : Bip R) (t : Latin R c) : Rainbow (graph p) (hue R c) := by
  refine ⟨fun _ _ => hue_symm p c,?_⟩
  rintro x y u v ⟨s,a,b,d,e⟩
  rcases a with a|a
  · have k := Or.resolve_left b (fun l => p a l)
    have l := Or.resolve_right d (fun j => p j k)
    have m := Or.resolve_left e (fun j => p l j)
    rw [hue_fwd c a,hue_rev p c k,hue_fwd c l,hue_rev p c m]
    exact four t a k l m s.2.1 s.2.2.2.2.1
  have k := Or.resolve_right b (fun l => p l a)
  have l := Or.resolve_left d (fun j => p k j)
  have m := Or.resolve_right e (fun j => p j l)
  rw [hue_rev p c a,hue_fwd c k,hue_rev p c l,hue_fwd c m]
  exact four t.swap a k l m s.2.1 s.2.2.2.2.1

#print axioms four
#print axioms rainbow
end Bounds810.AP
