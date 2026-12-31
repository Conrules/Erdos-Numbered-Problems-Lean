import ErdosGraph3.WengerCaps

/-!
# A vertex-deletion comparison for fixed forbidden patterns

Removing a vertex of degree at most d leaves at least
l−d edges. The resulting pattern can be labelled on one
fewer vertex. This comparison uses no size assumption on
the host and works with the infimum in the extended naturals.
-/

noncomputable section
namespace Bounds766.Fan
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

open scoped ENat
variable {V : Type*} [Fintype V] {n k l d m : ℕ}

lemma relabel (n : ℕ) (G : SimpleGraph V) (h : Fintype.card V = k)
    (e : m ≤ G.edgeSet.ncard) :
    minExtremalNumber n k m ≤ (extremalNumber n G : ℕ∞) := by
  let i : V ≃ Fin k := Fintype.equivOfCardEq (by rw [h,Fintype.card_fin])
  have b : m ≤ (G.map i.toEmbedding).edgeSet.ncard := by
    rwa [edgeSet_map,Set.ncard_image_of_injective _ i.toEmbedding.sym2Map.injective]
  rw [extremalNumber_congr_right (Iso.map i G)]
  exact fixed_bound n b

lemma delete_vertex (n : ℕ) (G : SimpleGraph (Fin (k+1))) (x : Fin (k+1))
    (u : m+D G x ≤ G.edgeSet.ncard) :
    minExtremalNumber n k m ≤ (extremalNumber n G : ℕ∞) := by
  have p : Fintype.card ↥({x}ᶜ : Set (Fin (k+1))) = k := by
    rw [Fintype.card_compl_set,Fintype.card_fin,Fintype.card_unique]
    omega
  have s : m ≤ (G.induce {x}ᶜ).edgeSet.ncard := by
    rw [Wenger.without_size]
    omega
  have z : G.induce {x}ᶜ ⊑ G := ⟨Copy.induce G {x}ᶜ⟩
  exact (relabel n _ p s).trans (ENat.natCast_le_natCast.mpr z.extremalNumber_le)

lemma low_degree (G : SimpleGraph V) (t : 2*G.edgeSet.ncard < (d+1)*Fintype.card V) :
    ∃ x, D G x ≤ d := by
  by_contra! bad
  have h := sum_le_sum (s := univ) fun x _ => (show d+1 ≤ D G x from bad x)
  rw [total_degree,sum_const,smul_eq_mul,card_univ,mul_comm] at h
  exact t.not_ge h

theorem fixed_delete (n : ℕ) (t : 2*l < (d+1)*(k+1)) (v : m+d ≤ l) :
    minExtremalNumber n k m ≤ minExtremalNumber n (k+1) l := by
  apply le_iInf₂
  intro G e
  obtain ⟨x,q⟩ := low_degree G (d := d) (by rwa [e,Fintype.card_fin])
  exact delete_vertex n G x (by omega)

theorem nine_to_eleven (n : ℕ) :
    minExtremalNumber n 7 9 ≤ minExtremalNumber n 8 11 :=
  fixed_delete n (d := 2) (by decide) (by decide)

#print axioms relabel
#print axioms fixed_delete
#print axioms nine_to_eleven
end Bounds766.Fan
