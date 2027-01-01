import ErdosGraph3.ShortCriticalPair
import ErdosGraph3.BurrTailDelete

/-!
# Two additional vertices in a critical set

Removing a nonadjacent pair leaves a clique on k of
the remaining k+1 vertices. Degree counting shows that
the entire critical graph misses at most five edges.
-/

noncomputable section
namespace Bounds87.Short
open Finset SimpleGraph Bounds627 RamseyGaps
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T U D A B : Finset V}
  {x y z : V} {k n t r s a b d : ℕ}

open Bounds545 Bounds545.Sparse

lemma lose (G : SimpleGraph V) (i : x ∈ S) (z : V) :
    Bounds567.deg G S z ≤ Bounds567.deg G (S.erase x) z + 1 := by
  have a := increase G (notMem_erase x S) z
  rw [insert_erase i] at a
  split at a <;> omega

lemma after_pair (h : Critical G S k) (i : x ∈ S) (j : y ∈ S) (a : x ≠ y)
    (q : ¬G.Adj x y) :
    edges G ((S.erase x).erase y) + 2*k ≤ edges G S := by
  have v := Bridge.erase_edges G i
  have u := Bridge.erase_edges G (mem_erase.mpr ⟨a.symm,j⟩)
  have w := increase G (notMem_erase x S) y
  rw [insert_erase i,if_neg q] at w
  have b : k ≤ Bounds567.deg G S x := h.degree i
  have c : k ≤ Bounds567.deg G S y := h.degree j
  omega

lemma extra (h : Critical G S k) (i : x ∈ S) (j : y ∈ S) (a : x ≠ y)
    (w : #((S.erase x).erase y) = k+1) (l : U ⊆ (S.erase x).erase y)
    (u : G.IsNClique k U) : k.choose 2+k ≤ edges G ((S.erase x).erase y)+2 := by
  let T := (S.erase x).erase y
  have e := u.card_eq
  obtain ⟨z,b,d⟩ := not_subset.mp (show ¬ T ⊆ U from
    fun r => by have v : #((S.erase x).erase y) ≤ #U := card_le_card r; omega)
  have m : U = T.erase z := by
    refine eq_of_subset_of_card_le (fun v g => mem_erase.mpr ⟨fun f => d (f ▸ g),l g⟩) ?_
    have := card_erase_add_one b
    unfold T at *
    omega
  have f : edges G (T.erase z) = k.choose 2 := by
    rw [←m]
    exact inside_clique u.isClique u.card_eq
  have v := Bridge.erase_edges G b
  have c : z ∈ S := (mem_erase.mp (mem_erase.mp b).2).2
  have y₀ := lose G i z
  have y₁ := lose G (mem_erase.mpr ⟨a.symm,j⟩) z
  have y₂ : k ≤ Bounds567.deg G S z := h.degree c
  unfold T at *
  omega

#print axioms lose
#print axioms after_pair
#print axioms extra
end Bounds87.Short
