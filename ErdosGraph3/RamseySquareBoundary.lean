import ErdosGraph3.RamseySquareFiber

/-!
# A rule for edges near one part or a transversal

Pure edges and transversals are reserved for the two given
colourings. A mixed r-edge is red when exactly r−1 of its
points lie in a common part, or when it meets r−1 parts.
A set of either kind with one further deviation is blue.
-/

noncomputable section
namespace Bounds562.Step.Square
open Finset Bounds86
open scoped Classical

variable {V I : Type} {f : V → I} {S T U : Finset V} {D : Finset I}
  {k m n r d e l s : ℕ} {i j : I}

variable {c : Finset V → Bool} {b : Bool}

def Near (f : V → I) (r : ℕ) (S : Finset V) :=
  r-1 ≤ #(S.image f) ∨ ∃ i, r-1 ≤ #(fiber f S i)

def Rule (f : V → I) (r : ℕ) (c : Finset V → Bool) :=
  ∀ S, #S = r → 2 ≤ #(S.image f) → #(S.image f) < r →
    c S = decide (Near f r S)

lemma Near.mono (a : Near f r T) (x : T ⊆ S) : Near f r S := by
  rcases a with h|⟨i,h⟩
  · exact .inl (h.trans (card_le_card (image_subset_image x)))
  exact .inr ⟨i,h.trans (card_le_card (fiber_mono x))⟩

lemma Rule.almost_image (v : Rule f r c) (p : 5 ≤ r)
    (x : #S = r) (y : #(S.image f) = r-1) : c S = true := by
  rw [v S x (by omega) (by omega)]
  exact decide_eq_true (.inl y.ge)

lemma Rule.twice_image (v : Rule f r c) (p : 5 ≤ r)
    (x : #S = r) (y : #(S.image f) = r-2) : c S = false := by
  rw [v S x (by omega) (by omega)]
  apply decide_eq_false
  rintro (a|⟨i,a⟩)
  · omega
  have := load_labels f S i
  omega

lemma at_least_two (x : #S = r) (a : 0 < #(fiber f S i)) (b : #(fiber f S i) < r) :
    2 ≤ #(S.image f) := by
  by_contra! h
  obtain ⟨j,l⟩ := one_label (f := f) (S := S) (by omega) (by omega)
  by_cases v : i = j
  · rw [v,l] at b; omega
  have u := load_two f S v
  rw [l] at u
  omega

lemma Rule.almost_fiber (v : Rule f r c) (p : 5 ≤ r)
    (x : #S = r) (y : #(fiber f S i) = r-1) : c S = true := by
  have := load_labels f S i
  rw [v S x (at_least_two (i := i) (f := f) x (by omega) (by omega)) (by omega)]
  exact decide_eq_true (.inr ⟨i,y.ge⟩)

lemma Rule.twice_fiber (v : Rule f r c) (p : 5 ≤ r)
    (x : #S = r) (y : #(fiber f S i) = r-2) : c S = false := by
  have := load_labels f S i
  rw [v S x (at_least_two (i := i) (f := f) x (by omega) (by omega)) (by omega)]
  apply decide_eq_false
  rintro (a|⟨j,a⟩)
  · omega
  by_cases v : i = j
  · rw [←v] at a; omega
  have u := load_two f S v
  omega

#print axioms Rule.twice_image
#print axioms Rule.twice_fiber
end Bounds562.Step.Square
