import ErdosGraph3.BicliqueMatrixSquare
import ErdosGraph3.PackCommon
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# The size Ramsey number in Erdős problem 560

We use the diagonal specialization of the Formal Conjectures definition.
The proposed host has two explicitly labelled parts.
-/

noncomputable section
namespace Bounds560
open Finset SimpleGraph Real Bounds560.Matrix Bounds567.Packing
open scoped Classical

variable {V W Z : Type} {G F : SimpleGraph V} {X : Finset W} {Y : Finset Z}
  {m n k a b : ℕ} {r t : ℝ} {A : W → Z → Prop}

def arrows (F : SimpleGraph V) (m n : ℕ) :=
  ∀ R : SimpleGraph V, R ≤ F → completePair m n ⊑ R ∨ completePair m n ⊑ (F \ R)

def admissible (m n : ℕ) : Set ℕ :=
  {e | ∃ v : ℕ, ∃ F : SimpleGraph (Fin v), F.edgeSet.ncard = e ∧ arrows F m n}

def size (n : ℕ) := sInf (admissible n n)

def host (a b : ℕ) : SimpleGraph (Fin (a+b)) :=
  (completePair a b).map finSumFinEquiv.toEmbedding

def left (a b : ℕ) (i : Fin a) : Fin (a+b) := finSumFinEquiv (.inl i)
def right (a b : ℕ) (j : Fin b) : Fin (a+b) := finSumFinEquiv (.inr j)

lemma host_adj (i : Fin a) (j : Fin b) : (host a b).Adj (left a b i) (right a b j) := by
  rw [host,map_adj]
  exact ⟨Sum.inl i,Sum.inr j,by simp [completePair,completeBipartiteGraph],rfl,rfl⟩

theorem host_size (a b : ℕ) : (host a b).edgeSet.ncard = a*b := by
  rw [host,edgeSet_map,Set.ncard_image_of_injective _ (Function.Embedding.injective _)]
  unfold completePair Set.ncard
  simp [encard_edgeSet_completeBipartiteGraph]
#print axioms host_adj
#print axioms host_size
end Bounds560
