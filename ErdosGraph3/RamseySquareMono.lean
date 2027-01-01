import ErdosGraph3.RamseySquareBoundary

/-!
# The two types of monochromatic sets in the product

A red set on at least r points can lose at most one point
on projection to the parts or on restriction to a single part.
A blue set larger than (r−2)² must already be a transversal or
lie in one part.
-/

noncomputable section
namespace Bounds562.Step.Square
open Finset Bounds86
open scoped Classical

variable {V I : Type} {f : V → I} {S T U : Finset V} {D : Finset I}
  {k m n r d e l s : ℕ} {i j : I}

variable {c : Finset V → Bool} {b : Bool}

lemma Rule.red_near (v : Rule f r c) (p : 5 ≤ r)
    (x : r ≤ #S) (h : MonoOn r c S true) : Near f r S := by
  obtain ⟨E,u,g⟩ := exists_subset_card_eq x
  apply Near.mono _ u
  by_cases a : #(E.image f) ≤ 1
  · obtain ⟨i,e⟩ := one_label (by omega : 0 < #E) a
    exact .inr ⟨i,by rw [e]; omega⟩
  by_cases b : r ≤ #(E.image f)
  · exact .inl (by omega)
  exact of_decide_eq_true ((v E g (by omega) (by omega)).symm.trans (h _ u g))

theorem Rule.red (v : Rule f r c) (p : 5 ≤ r)
    (x : r ≤ #S) (h : MonoOn r c S true) :
    #S ≤ #(S.image f)+1 ∨ ∃ i, #S ≤ #(fiber f S i)+1 := by
  rcases v.red_near p x h with a|⟨i,a⟩
  · left
    by_contra! w
    obtain ⟨E,u,g,y⟩ := repeat_image (e := 2) (d := r-2)
      (S := S) (f := f) (by omega) (by omega) (by omega)
    have j : #E = r := by omega
    exact Bool.false_ne_true ((v.twice_image p j y).symm.trans (h _ u j))
  right
  refine ⟨i,?_⟩
  by_contra! w
  obtain ⟨E,u,g,y⟩ := select_fiber (e := 2) (d := r-2)
    (S := S) (f := f) (i := i) (by omega) (by omega)
  have j : #E = r := by omega
  exact Bool.false_ne_true ((v.twice_fiber p j y).symm.trans (h _ u j))

theorem Rule.blue_near (v : Rule f r c) (p : 5 ≤ r)
    (h : MonoOn r c S false) (w : Near f r S) :
    #S ≤ #(S.image f) ∨ ∃ i, #S ≤ #(fiber f S i) := by
  rcases w with a|⟨i,a⟩
  · left
    by_contra! w
    obtain ⟨E,u,g,y⟩ := repeat_image (e := 1) (d := r-1)
      (S := S) (f := f) (by omega) a (by omega)
    have j : #E = r := by omega
    exact Bool.false_ne_true ((h _ u j).symm.trans (v.almost_image p j y))
  right
  refine ⟨i,?_⟩
  by_contra! w
  obtain ⟨E,u,g,y⟩ := select_fiber (e := 1) (d := r-1) a (by omega)
  have j : #E = r := by omega
  exact Bool.false_ne_true ((h _ u j).symm.trans (v.almost_fiber p j y))

theorem Rule.blue (v : Rule f r c) (p : 5 ≤ r)
    (x : (r-2)^2 < #S) (h : MonoOn r c S false) :
    #S ≤ #(S.image f) ∨ ∃ i, #S ≤ #(fiber f S i) := by
  apply v.blue_near p h
  by_contra w
  unfold Near at w
  push Not at w
  rw [sq] at x
  exact x.not_ge (rectangle (f := f) (by omega) fun i => by have := w.2 i; omega)

#print axioms Rule.red
#print axioms Rule.blue
end Bounds562.Step.Square
