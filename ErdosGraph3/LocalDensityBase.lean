import ErdosGraph3.BookDegreeResult
import ErdosGraph3.GapBiasedOff
import ErdosGraph3.ChromaLocalCopies

/-!
# Clique exponents in locally dense graphs, Erdős 667

The local edge requirement, maximum guaranteed clique size H and
liminf exponent c follow Formal Conjectures, Erdős 667. We count
edges on a set as unordered two-element subsets. The comparison
with the induced graph comes next.
-/

noncomputable section
namespace Bounds667
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Filter
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

/-- Local condition of Erdős 667, on an arbitrary vertex type. -/
def LocallyDense (p q : ℕ) (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, #S = p → q ≤ (G.induce (S : Set V)).edgeSet.ncard

def H (p q n : ℕ) := Nat.findGreatest
  (fun m => ∀ G : SimpleGraph (Fin n), LocallyDense p q G → ¬ G.CliqueFree m) n

def c (p q : ℕ) := liminf (fun n : ℕ => log (H p q n) / log n) atTop

def Strict (p : ℕ) :=
  StrictMonoOn (c p) (Set.Icc 1 ((p-1).choose 2 + 1))

def edges (G : SimpleGraph V) (S : Finset V) : Finset (Finset V) :=
  (S.powersetCard 2).filter fun E => G.IsClique (E : Set V)

lemma mem_edges : E ∈ edges G S ↔ E ∈ S.powersetCard 2 ∧ G.IsClique (E : Set V) :=
  mem_filter

lemma pair_mem (e : x ≠ y) : {x,y} ∈ edges G S ↔ x ∈ S ∧ y ∈ S ∧ G.Adj x y := by
  simp [mem_edges,mem_powersetCard,e,insert_subset_iff,singleton_subset_iff,and_assoc]

lemma edge_rep (u : E ∈ edges G S) :
    ∃ x ∈ S, ∃ y ∈ S, G.Adj x y ∧ E = {x,y} := by
  obtain ⟨x,a,y,b,e,rfl⟩ := Local.pair_rep (mem_edges.mp u).1
  exact ⟨x,a,y,b,((pair_mem e).mp u).2.2,rfl⟩

lemma to_pair (a : x ∈ S) (b : y ∈ S) (j : G.Adj x y) : {x,y} ∈ edges G S :=
  (pair_mem j.ne).mpr ⟨a,b,j⟩

lemma edge_subset (e : E ∈ edges G S) : E ⊆ S :=
  (mem_powersetCard.mp (mem_edges.mp e).1).1

lemma two (e : E ∈ edges G S) : #E = 2 := (mem_powersetCard.mp (mem_edges.mp e).1).2
#print axioms pair_mem
#print axioms edge_rep
#print axioms edge_subset
#print axioms two
end Bounds667
