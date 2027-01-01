import ErdosGraph3.BurrTailOne

/-!
# An obstruction within a two-edge budget

If the exterior has no removable vertex, each of its
vertices sees at least two vertices of the current graph.
Two such vertices account for at least three edges.
With a budget of two only an individual vertex can remain.
-/

noncomputable section
namespace Bounds545.Bridge
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z : V} {v w : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W}


open Sparse

lemma erase_edges (G : SimpleGraph V) (i : x ∈ P) :
    edges G (P.erase x) + Bounds567.deg G P x = edges G P := by
  have a := increase G (notMem_erase x P) x
  have b := add_edges G (notMem_erase x P)
  rw [insert_erase i,if_neg (G.irrefl (v := x)),add_zero] at a
  rw [insert_erase i] at b
  rw [a,b]

lemma two_high (i : x ∈ P) (j : y ∈ P) (e : x ≠ y) (l : x ∉ A) (q : y ∉ A)
    (p : A ⊆ P) (a : 2 ≤ Bounds567.deg G P x) (b : 2 ≤ Bounds567.deg G P y) :
    edges G A + 3 ≤ edges G P := by
  have u := erase_edges G i
  have v := erase_edges G (mem_erase.mpr ⟨e.symm,j⟩)
  have h := increase G (notMem_erase x P) y
  rw [insert_erase i] at h
  have r : A ⊆ (P.erase x).erase y := by
    intro z t
    exact mem_erase.mpr ⟨fun w => q (w ▸ t),mem_erase.mpr ⟨fun w => l (w ▸ t),p t⟩⟩
  have w := edges_mono G r
  split at h <;> omega

theorem forest_two (i : Disjoint A B) (b : edges G (A ∪ B) ≤ edges G A + 2)
    (p : ∀ x ∈ B, Bounds567.deg G A x ≤ 1) : Grows G A B := by
  intro T j l
  obtain ⟨x,a⟩ := l
  have q : x ∉ A := fun t => disjoint_left.mp i t (j a)
  by_contra! t
  have d (y : V) (k : y ∈ T) : 2 ≤ Bounds567.deg G (A ∪ T) y :=
    Nat.lt_of_not_ge (fun v => t y k (end_size.mpr v))
  have f : T = {x} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨a,fun y k => ?_⟩
    by_contra e
    have o := two_high (mem_union_right A k) (mem_union_right A a) e
      (fun r => disjoint_left.mp i r (j k)) q subset_union_left (d y k) (d x a)
    have z := edges_mono G (union_subset_union (Subset.rfl : A ⊆ A) j)
    omega
  have z := d x a
  rw [f,union_singleton,increase G q,if_neg (G.irrefl (v := x)),add_zero] at z
  have := p x (j a)
  omega

#print axioms erase_edges
#print axioms two_high
#print axioms forest_two
end Bounds545.Bridge
