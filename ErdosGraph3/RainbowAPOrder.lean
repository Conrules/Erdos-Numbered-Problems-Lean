import ErdosGraph3.RainbowAPBipartite

/-!
# One edge for each occupied cell

The two orientations are disjoint. In particular one
may count the support directly before making the graph
undirected.
-/

noncomputable section
namespace Bounds810.AP
open Finset SimpleGraph
open scoped Classical

variable {V K : Type*} {R : V → V → Prop} {c : V → V → K}
  {x y u v : V} {A B : Finset V} {n : ℕ}

lemma unit_sum (p : Bip R) (x y : V) :
    unitAt (graph p).Adj x y = unitAt R x y + unitAt (flip R) x y := by
  by_cases e : R x y
  · have d : ¬R y x := fun h => p e h
    simp [unitAt,graph,flip,e,d]
  by_cases d : R y x <;> simp [unitAt,graph,flip,e,d]

lemma count_graph [Fintype V] (p : Bip R) :
    (graph p).edgeSet.ncard = #(cells R univ univ) := by
  have h : weight (graph p).Adj univ univ =
      weight R univ univ + weight (flip R) univ univ := by
    simp only [weight_sum,degreeIn,unit_sum p,sum_add_distrib]
  rw [weight_flip] at h
  unfold weight at h
  rw [cell_count] at h
  push_cast at h
  exact_mod_cast (show ((graph p).edgeSet.ncard:ℝ) = #(cells R univ univ) by linarith)

def FourFree (S : Finset ℕ) : Prop :=
  ∀ ⦃a b c d⦄, a ∈ S → b ∈ S → c ∈ S → d ∈ S → a+c = b+b → b+d = c+c → b = c

def family (n : ℕ) := (range n).powerset.filter FourFree

lemma family_nonempty (n : ℕ) : (family n).Nonempty :=
  ⟨∅,by simp [family,FourFree]⟩

def best (n : ℕ) := (exists_max_image (family n) card (family_nonempty n)).choose

def r4 (n : ℕ) := #(best n)

theorem best_spec (n : ℕ) :
    best n ⊆ range n ∧ FourFree (best n) ∧ #(best n) = r4 n := by
  have h : best n ∈ family n := (exists_max_image _ card (family_nonempty n)).choose_spec.1
  exact ⟨mem_powerset.mp (mem_filter.mp h).1,(mem_filter.mp h).2,rfl⟩

theorem r4_max {S : Finset ℕ} (a : S ⊆ range n) (t : FourFree S) : #S ≤ r4 n :=
  (exists_max_image _ card (family_nonempty n)).choose_spec.2 S
    (mem_filter.mpr ⟨mem_powerset.mpr a,t⟩)

#print axioms count_graph
#print axioms best_spec
#print axioms r4_max
end Bounds810.AP
