import ErdosGraph3.ShadowAngleCross

/-!
# Partitioning the earlier neighbours of the last edge

Every eligible neighbour meets the last edge at exactly
one of the two points used by the extension.
-/

noncomputable section
namespace Bounds1178.Angles
open Finset Bounds810 Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H B S E F L M N : Finset (Finset V)}
  {A C : Finset (Finset V × Finset V)} {h k κ n r : ℕ}
  {e f g j l D : Finset V} {i x y z u v : V} {p : Finset V × Finset V}
  {ε δ : ℝ}

def prior (A : Finset (Finset V × Finset V)) (g : Finset V)
    (S : Finset (Finset V)) := S.filter (fun e => (g,e) ∈ A)

lemma mem_prior : e ∈ prior A g S ↔ e ∈ S ∧ (g,e) ∈ A := mem_filter

def group (A : Finset (Finset V × Finset V)) (g : Finset V)
    (S : Finset (Finset V)) (x : V) := (prior A g S).filter (fun e => e ∩ g = {x})

lemma is_hinge (A : Finset (Finset V × Finset V)) (g : Finset V)
    (S : Finset (Finset V)) (x : V) : Hinge g x (group A g S x) :=
  fun _ p => (mem_filter.mp p).2

lemma member_side (a : Shape H h) (l : Linear H h) (v : Valid H A)
    (w : points S ∩ g = {x,y}) (p : e ∈ prior A g S) :
    e ∈ group A g S x ∨ e ∈ group A g S y := by
  obtain ⟨s,i⟩ := mem_prior.mp p
  obtain ⟨m,n,d,z,b,c⟩ := v.legal i
  have r : z ∈ points S ∩ g := mem_inter.mpr ⟨Trim.in_union s c,b⟩
  have u : e ∩ g = {z} := by
    ext t
    rw [mem_inter,mem_singleton]
    constructor
    · rintro ⟨q,h1⟩
      by_contra t1
      exact d (l.unique a m n h1 b q c t1)
    · rintro rfl
      exact ⟨c,b⟩
  rw [w,mem_insert,mem_singleton] at r
  rcases r with rfl|rfl
  · exact Or.inl (mem_filter.mpr ⟨p,u⟩)
  · exact Or.inr (mem_filter.mpr ⟨p,u⟩)

lemma partition_sides (a : Shape H h) (l : Linear H h) (v : Valid H A)
    (w : points S ∩ g = {x,y}) (d : x ≠ y) :
    group A g S x ∪ group A g S y = prior A g S ∧
    Disjoint (group A g S x) (group A g S y) := by
  refine ⟨Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
    (fun _ t => mem_union.mpr (member_side a l v w t)), disjoint_left.mpr ?_⟩
  intro e t u
  have j := ((is_hinge A g S x) t).symm.trans ((is_hinge A g S y) u)
  exact d (by simpa using j)

#print axioms is_hinge
#print axioms member_side
#print axioms partition_sides
end Bounds1178.Angles
