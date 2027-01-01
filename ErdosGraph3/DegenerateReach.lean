import ErdosGraph3.DegenerateSeparate
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Growing a set through reachable vertices

A nonempty remainder of the component meeting the
root set always has an edge back to the placed part.
-/

noncomputable section
namespace Bounds545.Sparse
open Finset SimpleGraph Bounds567 Bounds545.Forest RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {i k m n f s z a b d h r t N : ℕ} {e : V → W}


def Rooted (G : SimpleGraph V) (A P : Finset V) :=
  ∀ x ∈ P, ∃ y ∈ A, G.Reachable y x

lemma carried (p : Separate G A) (r : G.Reachable x y) (i : x ∈ A) : y ∈ A := by
  obtain ⟨r⟩ := r
  induction r with
  | nil => exact i
  | cons e _ ih =>
    apply ih
    by_contra b
    exact p _ i _ b e

lemma front (p : Separate G P) (h : Rooted G A P) (i : A ⊆ P)
    (b : (P \ A).Nonempty) : ∃ x ∈ P \ A, 0 < deg G A x := by
  by_contra! v
  have k : Separate G A := by
    intro x j y t e
    have a : y ∈ P := by
      by_contra w
      exact p x (i j) y w e
    have s : 0 < deg G A y := card_pos.mpr ⟨x,mem_near.mpr ⟨j,e.symm⟩⟩
    exact s.not_ge (v y (mem_sdiff.mpr ⟨a,t⟩))
  obtain ⟨x,a⟩ := b
  obtain ⟨l,t⟩ := mem_sdiff.mp a
  obtain ⟨y,j,e⟩ := h x l
  exact t (carried k e j)

variable [Fintype V]

def component (G : SimpleGraph V) (A : Finset V) :=
  univ.filter fun x => ∃ y ∈ A, G.Reachable y x

lemma subset_component (G : SimpleGraph V) (A : Finset V) : A ⊆ component G A :=
  fun x i => mem_filter.mpr ⟨mem_univ _,x,i,.rfl⟩

lemma rooted_component (G : SimpleGraph V) (A : Finset V) : Rooted G A (component G A) :=
  fun _ i => (mem_filter.mp i).2

lemma separate_component (G : SimpleGraph V) (A : Finset V) : Separate G (component G A) := by
  intro x i y j e
  obtain ⟨z,w,r⟩ := rooted_component G A x i
  exact j (mem_filter.mpr ⟨mem_univ _,z,w,r.trans e.reachable⟩)

#print axioms carried
#print axioms front
#print axioms subset_component
#print axioms rooted_component
#print axioms separate_component
end Bounds545.Sparse
