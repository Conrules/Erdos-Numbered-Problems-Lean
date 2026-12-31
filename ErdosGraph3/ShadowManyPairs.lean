import ErdosGraph3.ShadowManyBase
import ErdosGraph3.ShadowUniformFork

/-!
# Each cross-pair requires its own additional edge

For two edges meeting at a root, choose one witness
for every covered pair between their other vertices.
Linearity makes this map injective.
-/

noncomputable section
namespace Bounds1178.Many
open Finset SimpleGraph Bounds810 Filter Bounds1178.Blocks
open scoped Classical

variable {V : Type} {H E F : Finset (Finset V)} {h k κ n r : ℕ}
  {e f g j D : Finset V} {i x y z u v : V} {p q : V × V}
  {ε δ : ℝ}

def crossPairs (H : Finset (Finset V)) (i : V) (e f : Finset V) :=
  cells (graph H).Adj (e.erase i) (f.erase i)

def pick (H : Finset (Finset V)) (p : V × V) : Finset V :=
  if a : ∃ g ∈ H, p.1 ∈ g ∧ p.2 ∈ g then a.choose else ∅

lemma data (m : p ∈ crossPairs H i e f) :
    p.1 ∈ e ∧ p.2 ∈ f ∧ i ≠ p.1 ∧ i ≠ p.2 ∧ p.1 ≠ p.2 ∧
      pick H p ∈ H ∧ p.1 ∈ pick H p ∧ p.2 ∈ pick H p := by
  obtain ⟨x,y⟩ := p
  obtain ⟨l,r,d,a⟩ := mem_cells.mp m
  obtain ⟨b,s⟩ := mem_erase.mp l
  obtain ⟨c,t⟩ := mem_erase.mp r
  refine ⟨s,t,b.symm,c.symm,d,?_⟩
  simp only [pick,dif_pos a]
  exact a.choose_spec

lemma apart (s : Fork H i e f) (a : Shape H h) (k : Linear H h)
    (m : p ∈ crossPairs H i e f) : pick H p ≠ e ∧ pick H p ≠ f := by
  obtain ⟨x,y,dx,dy,_,_,b,c⟩ := data m
  exact ⟨fun q => s.rev.outside a k y dy (q ▸ c),fun q => s.outside a k x dx (q ▸ b)⟩

lemma injective (s : Fork H i e f) (a : Shape H h) (k : Linear H h) :
    Set.InjOn (pick H) (crossPairs H i e f : Set (V × V)) := by
  intro p m q n t
  obtain ⟨x,y,_,_,_,u,b,c⟩ := data m
  obtain ⟨w,z,_,_,_,_,d,l⟩ := data n
  rw [← t] at d l
  refine Prod.ext (by_contra fun g => (apart s a k m).1 ?_)
    (by_contra fun g => (apart s a k m).2 ?_)
  · exact k.unique a u s.left b d x w g
  · exact k.unique a u s.right c l y z g

#print axioms data
#print axioms apart
#print axioms injective
end Bounds1178.Many
