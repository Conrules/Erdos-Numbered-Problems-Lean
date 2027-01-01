import ErdosGraph3.TriangleUniversalTable

/-!
# Testing the finite contact table

The table preserves independence of the contact and
separates disjoint contacts. For projected independent sets
we will only need seven candidates.
-/

noncomputable section
namespace Bounds544.Interface
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

abbrev stable {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y

lemma stable_iff {V : Type} (G : SimpleGraph V) (S : Finset V) :
    stable G S ↔ Gᶜ.IsClique (S : Set V) := by
  constructor
  · exact fun t x i y j e => ⟨e,t x i y j⟩
  exact fun t _ i _ j e => (t i j e.ne).2 e

lemma independent8 : ∀ A : Finset Four, stable cycle4 A → stable wagner (attach A) := by
  decide +kernel

lemma separated8 : ∀ A B : Finset Four,
    (∀ x ∈ A, x ∉ B) → ∀ y ∈ attach A, y ∉ attach B := by
  decide +kernel

def options : Finset (Finset Four) := {∅,{0},{1},{2},{3},{0,1},{2,3}}

abbrev testP (P : Finset Eight) (I : Finset Four) : Prop :=
  stable cycle4 I ∧ #P ≤ #I+1 ∧
    ∀ x ∈ I, ∀ A : Finset Four, x ∈ A → stable cycle4 A → ∃ v ∈ attach A, v ∈ P

#print axioms stable_iff
#print axioms independent8
#print axioms separated8
end Bounds544.Interface
