import ErdosGraph3.LocalGirthForest

/-!
# Balls and distance layers inside a finite vertex set

The layers are defined recursively. Membership in a new
layer provides a predecessor, and every edge from a ball
that leaves it ends in the next layer.
-/

noncomputable section
namespace Bounds667.Sphere
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open Bounds667.Growth (Floor increase)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u v w : V} {n N m k p q r t a b d i j h K : ℕ}

def disk (G : SimpleGraph V) (S : Finset V) (x : V) : ℕ → Finset V
  | 0 => {x}
  | n+1 => disk G S x n ∪ S.filter (fun z => ∃ y ∈ disk G S x n, G.Adj z y)

def shell (G : SimpleGraph V) (S : Finset V) (x : V) : ℕ → Finset V
  | 0 => {x}
  | n+1 => disk G S x (n+1) \ disk G S x n

lemma step : z ∈ disk G S x (i+1) ↔
    z ∈ disk G S x i ∨ (z ∈ S ∧ ∃ y ∈ disk G S x i, G.Adj z y) := by
  rw [disk,mem_union,mem_filter]

lemma ring_mem : z ∈ shell G S x (i+1) ↔
    z ∈ disk G S x (i+1) ∧ z ∉ disk G S x i := by
  rw [shell,mem_sdiff]

lemma old : disk G S x i ⊆ disk G S x (i+1) := fun _ u => step.mpr (.inl u)

lemma root (G : SimpleGraph V) (S : Finset V) (x : V) (i : ℕ) : x ∈ disk G S x i := by
  induction i with
  | zero => exact mem_singleton_self x
  | succ i w => exact old w

lemma within (a : x ∈ S) : disk G S x i ⊆ S := by
  induction i with
  | zero => exact singleton_subset_iff.mpr a
  | succ i w =>
    intro z b
    rcases step.mp b with r|r
    · exact w r
    exact r.1

lemma boundary : shell G S x i ⊆ disk G S x i := by
  cases i
  · exact Subset.rfl
  exact fun _ u => (ring_mem.mp u).1

lemma entry (a : z ∈ shell G S x (i+1)) :
    z ∈ S ∧ ∃ y ∈ disk G S x i, G.Adj z y :=
  (step.mp (ring_mem.mp a).1).resolve_left (ring_mem.mp a).2

lemma forward (v : z ∈ disk G S x i) (e : G.Adj z y) (a : y ∈ S)
    (w : y ∉ disk G S x i) : y ∈ shell G S x (i+1) :=
  ring_mem.mpr ⟨step.mpr (.inr ⟨a,z,v,e.symm⟩),w⟩

#print axioms within
#print axioms boundary
#print axioms entry
#print axioms forward
end Bounds667.Sphere
