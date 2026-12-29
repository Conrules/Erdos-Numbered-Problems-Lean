import ErdosGraph3.ForcingGrowthFinite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Thinning a host avoiding all patterns at once

For the variable threshold subtract one before normalizing
by the number of pairs. Deleting each vertex once counts
each edge as lost twice. The proof includes the case in
which there are no patterns with the requested parameters.
-/

noncomputable section
namespace Bounds766.Sampling
open Finset SimpleGraph Bounds766.Growth
open scoped Classical

variable {k l n m p r a b : ℕ}

def avoid (k l : ℕ) {V : Type*} (G : SimpleGraph V) :=
  ∀ H : SimpleGraph (Fin k), H.edgeSet.ncard = l → ¬H ⊑ G

abbrev best (n k l : ℕ) := forcingNumber n k l - 1

lemma free_bound {V : Type*} [Fintype V] (G : SimpleGraph V) (f : avoid k l G)
    (s : Fintype.card V = n) : G.edgeSet.ncard ≤ best n k l := by
  let i : V ≃ Fin n := Fintype.equivOfCardEq (by rw [s,Fintype.card_fin])
  let J := G.map i.toEmbedding
  have a : J.edgeSet.ncard = G.edgeSet.ncard := by
    unfold J
    rw [edgeSet_map,Set.ncard_image_of_injective _ i.toEmbedding.sym2Map.injective]
  have d : G.edgeSet.ncard < forcingNumber n k l := by
    by_contra! h
    obtain ⟨H,w,c⟩ := force_above (h.trans_eq a.symm) J rfl
    exact f _ w (c.trans (Iso.map i G).symm.isContained)
  unfold best
  omega

lemma remove {G : SimpleGraph (Fin (n+1))} (f : avoid k l G) (v : Fin (n+1)) :
    #G.edgeFinset ≤ best n k l + G.degree v := by
  have s : Fintype.card ↥({v}ᶜ : Set (Fin (n+1))) = n := by
    rw [Fintype.card_compl_set,Fintype.card_fin,Fintype.card_unique]
    omega
  have u := free_bound (G.induce {v}ᶜ) (k := k) (l := l)
    (fun H w h => f H w (h.trans ⟨Copy.induce G {v}ᶜ⟩)) s
  apply Nat.sub_le_iff_le_add.mp
  rw [← card_edgeFinset_deleteIncidenceSet,← card_edgeFinset_induce_compl_singleton,
    ← Set.ncard_coe_finset,coe_edgeFinset]
  exact u

theorem remove_one (n k l : ℕ) :
    (n-1)*best (n+1) k l ≤ (n+1)*best n k l := by
  by_cases h : 1 < forcingNumber (n+1) k l
  · have bad : ¬Forces (n+1) k l (best (n+1) k l) :=
      fun r => (show best (n+1) k l < forcingNumber (n+1) k l by unfold best; omega).not_ge
        (forcing_le r)
    unfold Forces at bad
    push Not at bad
    obtain ⟨G,e,f⟩ := bad
    have u : avoid k l G := fun H w ⟨i⟩ => (f H w).false i
    have q := sum_le_sum (s := univ) fun v _ => remove (G := G) (k := k) (l := l) u v
    rw [sum_const,sum_add_distrib,sum_const,smul_eq_mul,smul_eq_mul,card_univ,
      Fintype.card_fin,sum_degrees_eq_twice_card_edges] at q
    rw [edges] at e
    rw [e] at q
    rcases n with _|n
    · simp
    rw [Nat.add_sub_cancel]
    linarith only [q]
  have : best (n+1) k l = 0 := by unfold best; omega
  simp [this]

theorem thin (h : 2 ≤ n) (v : n ≤ m) (k l : ℕ) :
    best m k l * n * (n-1) ≤ best n k l * m * (m-1) := by
  induction m, v using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    rw [Nat.add_sub_cancel]
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < m-1)
    linarith only [Nat.mul_le_mul_right (n*(n-1)) (remove_one m k l),
      Nat.mul_le_mul_left (m+1) ih]

#print axioms free_bound
#print axioms remove_one
#print axioms thin
end Bounds766.Sampling
