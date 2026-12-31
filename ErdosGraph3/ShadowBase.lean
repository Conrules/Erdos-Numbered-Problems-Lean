import ErdosGraph3.RainbowSquareBase

/-!
# Erdős 1178, the Brown–Erdős–Sós (7,4) problem

We require any four distinct triples to span at least
eight vertices. A pair violating linearity uses exactly
four vertices. Two such pairs with no common triple must
have disjoint vertex sets.

See https://www.erdosproblems.com/1178 and Wu and Peng,
Shadow densities and improved bounds for the Brown–Erdős–Sós
(k+3,k)-problem, https://doi.org/10.5281/zenodo.25067086.
-/

noncomputable section
namespace Bounds1178
open Finset SimpleGraph Bounds810
open scoped Classical

variable {V : Type*} {H F : Finset (Finset V)}
  {e f g j S : Finset V} {x y z u v w i a b c d : V} {n : ℕ}

structure BES (H : Finset (Finset V)) : Prop where
  size : ∀ ⦃e⦄, e ∈ H → #e = 3
  wide : ∀ ⦃e f g j⦄, e ∈ H → f ∈ H → g ∈ H → j ∈ H →
    Separate e f g j → 8 ≤ #((e ∪ f) ∪ (g ∪ j))

def Linear (H : Finset (Finset V)) : Prop :=
  ∀ ⦃e f⦄, e ∈ H → f ∈ H → #(e ∪ f) ≤ 4 → e = f

def Near (e f : Finset V) : Prop := e ≠ f ∧ #(e ∪ f) ≤ 4

def Guard (H : Finset (Finset V)) (S : Finset V) : Prop :=
  ∀ ⦃e f⦄, e ∈ H → f ∈ H → Near e f → e ∪ f ⊆ S

lemma BES.mono (h : BES H) (u : F ⊆ H) : BES F where
  size := fun _ a => h.size (u a)
  wide := fun _ _ _ _ a b c d => h.wide (u a) (u b) (u c) (u d)

lemma near_size (h : BES H) (p : e ∈ H) (q : f ∈ H) (a : Near e f) :
    #(e ∪ f) = 4 := by
  have t : 3 < #(e ∪ f) := by
    by_contra! b
    have r : e = e ∪ f := eq_of_subset_of_card_le subset_union_left (by rwa [h.size p])
    have s : f = e ∪ f := eq_of_subset_of_card_le subset_union_right (by rwa [h.size q])
    exact a.1 (r.trans s.symm)
  exact le_antisymm a.2 t

lemma near_disjoint (h : BES H) (p : e ∈ H) (q : f ∈ H) (r : g ∈ H) (s : j ∈ H)
    (a : Near e f) (b : Near g j) (eg : e ≠ g) (ej : e ≠ j)
    (fg : f ≠ g) (fj : f ≠ j) : Disjoint (e ∪ f) (g ∪ j) := by
  rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
  have t := h.wide p q r s ⟨a.1,eg,ej,fg,fj,b.1⟩
  have u := card_union_add_card_inter (e ∪ f) (g ∪ j)
  have := a.2
  have := b.2
  omega

#print axioms BES.mono
#print axioms near_size
#print axioms near_disjoint
end Bounds1178
