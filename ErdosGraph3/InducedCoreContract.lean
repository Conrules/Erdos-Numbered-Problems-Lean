import ErdosGraph3.InducedCoreBlock

/-!
# Contracting the central set to a single vertex

The root records whether an exterior vertex has a contact
in the central set. On the exterior the graph is unchanged.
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

/-- Retain B unchanged and identify the vertices of A with a root z. -/
def contract (G : SimpleGraph V) (A : Finset V) (z : V) : SimpleGraph V where
  Adj x y := (x ≠ z ∧ y ≠ z ∧ G.Adj x y) ∨
    (x = z ∧ y ≠ z ∧ 0 < deg G A y) ∨ (y = z ∧ x ≠ z ∧ 0 < deg G A x)
  symm := ⟨by
    rintro x y (⟨u,v,e⟩|h|h)
    · exact .inl ⟨v,u,e.symm⟩
    · exact .inr (.inr h)
    exact .inr (.inl h)⟩
  loopless := ⟨by intro x; by_cases i : x = z <;> simp [i]⟩

lemma same (G : SimpleGraph V) (A : Finset V) (j : x ≠ z) (l : y ≠ z) :
    (contract G A z).Adj x y ↔ G.Adj x y := by simp [contract,j,l]

lemma to_root (G : SimpleGraph V) (A : Finset V) (j : x ≠ z) :
    (contract G A z).Adj x z ↔ 0 < deg G A x := by simp [contract,j]

lemma same_deg (G : SimpleGraph V) (A : Finset V) (v : z ∉ B) (l : x ≠ z) :
    deg (contract G A z) B x = deg G B x := by
  apply congrArg Finset.card
  ext y
  by_cases i : y ∈ B
  · rw [mem_near,mem_near,same G A l (fun h => v (h ▸ i))]
  simp [mem_near,i]

lemma same_edges (G : SimpleGraph V) (A : Finset V) (v : z ∉ B) :
    #(edges (contract G A z) B) = #(edges G B) := by
  have h := sum_congr (s₁:=B) rfl
    (fun x i => same_deg G A v (show x ≠ z from fun h => v (h ▸ i)))
  rw [handshake,handshake] at h
  omega

lemma root_deg (G : SimpleGraph V) (A : Finset V) (i : x ≠ z) :
    deg (contract G A z) {z} x = if 0 < deg G A x then 1 else 0 := by
  by_cases e : 0 < deg G A x
  · have := (to_root G A i).mpr e
    rw [if_pos e]
    rw [deg,near,card_filter,sum_singleton,if_pos this]
  have l := mt (to_root G A i).mp e
  simp only [if_neg e]
  simp [deg,near,l]

#print axioms same_deg
#print axioms same_edges
#print axioms root_deg
end Bounds614
