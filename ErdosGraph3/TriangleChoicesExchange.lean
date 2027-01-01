import ErdosGraph3.SquareThinExponent

/-!
# Exchanging the bits on a specified subset

The argument for four vertices used events that fixed single
bits. For five vertices the same edge can occur in multiple
triangles. We will count assignments by exchanging whole blocks
of bits, each subject to one forbidden pattern.
-/

noncomputable section
namespace Bounds667.Choices
open Finset SimpleGraph Real
open scoped Classical

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
  {D B : Finset Y} {x y : X} {A : Finset X}
  {U : X → Finset Y} {f : X → Finset Y} {d r m n k b w t : ℕ}

def write (D σ B : Finset Y) := B ∪ (σ \ D)

lemma write_inside (σ : Finset Y) (u : B ⊆ D) : write D σ B ∩ D = B := by
  ext z
  simp only [write,mem_inter,mem_union,mem_sdiff]
  exact ⟨fun i => i.1.resolve_right (fun h => h.2 i.2),fun i => ⟨Or.inl i,u i⟩⟩

lemma undo (σ : Finset Y) (u : B ⊆ D) : write D (write D σ B) (σ ∩ D) = σ := by
  ext z
  simp only [write,mem_union,mem_inter,mem_sdiff]
  have w : z ∈ B → z ∈ D := fun h => u h
  tauto

lemma outside (σ : Finset Y) (u : B ⊆ D) {T : Finset Y} (j : Disjoint D T) :
    write D σ B ∩ T = σ ∩ T := by
  ext z
  simp only [write,mem_union,mem_inter,mem_sdiff]
  have a : z ∈ B → z ∈ D := fun h => u h
  have b : z ∈ D → z ∈ T → False := fun h i => disjoint_left.mp j h i
  tauto

def change (D : Finset Y) (u : Finset Y × Finset Y) :=
  (write D u.1 u.2, u.1 ∩ D)

lemma involution {u : Finset Y × Finset Y} (h : u.2 ⊆ D) :
    change D (change D u) = u := by
  simp only [change,undo _ h,write_inside _ h]
#print axioms write_inside
#print axioms undo
#print axioms outside
#print axioms involution
end Bounds667.Choices
