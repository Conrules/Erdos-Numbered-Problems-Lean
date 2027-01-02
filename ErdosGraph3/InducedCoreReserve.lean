import ErdosGraph3.InducedCoreCounts

/-!
# Keeping witnesses to two neighbours per vertex

If an auxiliary vertex set is supported by the large set C,
retain at most two witnesses in C for each auxiliary vertex.
-/

noncomputable section
namespace Bounds614
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

/-- Every vertex of X has two neighbours in T. -/
def Sees (G : SimpleGraph V) (X T : Finset V) :=
  ∀ x ∈ X, 2 ≤ deg G T x

lemma Sees.mono (h : Sees G X T) (u : A ⊆ X) (v : T ⊆ B) :
    Sees G A B := fun x i => (h _ (u i)).trans (Bounds614.mono G v x)

lemma Sees.union (p : Sees G A T) (q : Sees G B T) : Sees G (A ∪ B) T := by
  intro x i
  exact (mem_union.mp i).elim (p x) (q x)

theorem reserve (h : Sees G X T) :
    ∃ R ⊆ T, #R ≤ 2*#X ∧ Sees G X R := by
  have j : ∀ x : V, ∃ B ⊆ T, #B ≤ 2 ∧ (x ∈ X → 2 ≤ deg G B x) := by
    intro x
    by_cases i : x ∈ X
    · obtain ⟨B,v,w,q⟩ := chosen (h x i)
      exact ⟨B,v,w.le,fun _ => w.ge.trans (contained (Subset.refl _) q)⟩
    exact ⟨∅,empty_subset _,by simp,fun u => (i u).elim⟩
  choose B b w d using j
  refine ⟨X.biUnion B,biUnion_subset.mpr (fun x _ => b x),?_,?_⟩
  · rw [mul_comm]
    exact card_biUnion_le_card_mul X B 2 (fun x _ => w x)
  intro x i
  exact (d x i).trans (Bounds614.mono G (subset_biUnion_of_mem B i) _)

theorem keep (h : Sees G X (C ∪ X)) :
    ∃ R ⊆ C, #R ≤ 2*#X ∧ Sees G X (R ∪ X) := by
  obtain ⟨B,u,v,y⟩ := reserve h
  refine ⟨B ∩ C,inter_subset_right,(card_le_card inter_subset_left).trans v,
    y.mono (Subset.refl _) ?_⟩
  intro x i
  rcases mem_union.mp (u i) with e|e
  · exact mem_union_left _ (mem_inter.mpr ⟨i,e⟩)
  exact mem_union_right _ e

#print axioms Sees.mono
#print axioms reserve
#print axioms keep
end Bounds614
