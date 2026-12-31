import ErdosGraph3.RainbowSquareCycle
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite

/-!
# The triples give edge-disjoint triangles with no others

A pair of distinct same-colour leaves cannot have a
second common neighbour. Thus the tripartite graph
recording the repeated incidences has only its intended
triangles. The properness assumption is unnecessary here.
-/

noncomputable section
namespace Bounds810
open Finset SimpleGraph
open scoped Classical

variable {V K : Type*} {G : SimpleGraph V} {c : V → V → K}
  {a b d x y z w : V} {i j : K} {n : ℕ}

variable [Fintype V]

open SimpleGraph.TripartiteFromTriangles

def bad (G : SimpleGraph V) (c : V → V → K) :=
  (univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2 ∧ next G c p.1 p.2 ≠ p.2

def triples (G : SimpleGraph V) (c : V → V → K) :=
  (bad G c).image fun p => (p.1,p.2,next G c p.1 p.2)

lemma size_triples (G : SimpleGraph V) (c : V → V → K) :
    #(triples G c) = #(bad G c) := by
  apply card_image_of_injOn
  rintro ⟨x,y⟩ _ ⟨u,v⟩ _ e
  exact Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).1

lemma mem_triples :
    (x,y,z) ∈ triples G c ↔ G.Adj x y ∧ next G c x y ≠ y ∧ next G c x y = z := by
  simp [triples,bad,and_assoc]

lemma leaves (h : (x,y,z) ∈ triples G c) :
    G.Adj x y ∧ G.Adj x z ∧ c x y = c x z ∧ y ≠ z := by
  obtain ⟨a,b,rfl⟩ := mem_triples.mp h
  exact ⟨a,(same a c).1,(same a c).2.symm,b.symm⟩

lemma disjoint_triangles (r : Rainbow G c) : ExplicitDisjoint (triples G c) where
  inj₀ := by
    intro x y z w p q
    obtain ⟨a,b,e,h⟩ := leaves p
    exact r.unique a b e h (leaves q).1 (leaves q).2.1
  inj₁ := by
    intro x y z w p q
    obtain ⟨a,_,e⟩ := mem_triples.mp p
    obtain ⟨b,_,f⟩ := mem_triples.mp q
    exact next_inj a b (e.trans f.symm)
  inj₂ := fun _ _ _ _ p q => (mem_triples.mp p).2.2.symm.trans (mem_triples.mp q).2.2

lemma no_accidental (r : Rainbow G c) : NoAccidental (triples G c) where
  eq_or_eq_or_eq := by
    intro x w y y' z z' p q t
    obtain ⟨a,b,e,h⟩ := leaves p
    exact .inl (r.unique a b e h (leaves t).1 (leaves q).2.1).symm

#print axioms size_triples
#print axioms disjoint_triangles
#print axioms no_accidental
end Bounds810
