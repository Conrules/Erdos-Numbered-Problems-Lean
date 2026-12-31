import ErdosGraph3.GapRamseySubset
import Mathlib.Data.Finset.Sum

/-!
# Joining two colourings by blue edges

A red clique is confined to one part. A blue clique
may use both parts and is bounded by the sum of the two
blue clique bounds.
-/

noncomputable section
namespace RamseyGaps.Blocks
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {k l m n s t d : ℕ} {x y : ℝ}

def apart (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj a b := match a,b with
    | .inl x,.inl y => G.Adj x y
    | .inr x,.inr y => H.Adj x y
    | _,_ => False
  symm := ⟨by
    rintro (a|a) (b|b) t
    · exact G.adj_symm t
    · contradiction
    · contradiction
    exact H.adj_symm t⟩
  loopless := ⟨by rintro (x|x);exact G.irrefl;exact H.irrefl⟩

variable [Fintype V] [Fintype W]

theorem apart_avoid (g : Avoid G univ k m) (h : Avoid H univ k n) :
    Avoid (apart G H) univ k (m+n) := by
  constructor
  · intro T _ c
    have l : #T.toLeft ≤ k :=
      g.1 (subset_univ _) (fun _ i _ j e =>
        c (mem_toLeft.mp i) (mem_toLeft.mp j) (by simpa using e))
    have r : #T.toRight ≤ k :=
      h.1 (subset_univ _) (fun _ i _ j e =>
        c (mem_toRight.mp i) (mem_toRight.mp j) (by simpa using e))
    have w := T.card_toLeft_add_card_toRight
    rcases T.toLeft.eq_empty_or_nonempty with a|⟨x,i⟩
    · rw [a,card_empty] at w
      omega
    rcases T.toRight.eq_empty_or_nonempty with b|⟨y,j⟩
    · rw [b,card_empty] at w
      omega
    exact False.elim (c (mem_toLeft.mp i) (mem_toRight.mp j) (by simp))
  intro T _ c
  have l : #T.toLeft ≤ m := by
    apply g.2 (subset_univ _)
    intro _ i _ j e
    exact ⟨e,(c (mem_toLeft.mp i) (mem_toLeft.mp j) (by simpa using e)).2⟩
  have r : #T.toRight ≤ n := by
    apply h.2 (subset_univ _)
    intro _ i _ j e
    exact ⟨e,(c (mem_toRight.mp i) (mem_toRight.mp j) (by simpa using e)).2⟩
  rw [←T.card_toLeft_add_card_toRight]
  exact Nat.add_le_add l r
#print axioms apart_avoid
end RamseyGaps.Blocks
