import ErdosGraph3.ShadowBase

/-!
# At most two other triples conflict with a given triple

Each member adds at most one vertex to the centre. Hence
any four would be supported on at most seven vertices.
-/

noncomputable section
namespace Bounds1178
open Finset SimpleGraph Bounds810
open scoped Classical

variable {V : Type*} {H F : Finset (Finset V)}
  {e f g j S : Finset V} {x y z u v w i a b c d : V} {n : ℕ}

def cluster (H : Finset (Finset V)) (e : Finset V) :=
  H.filter fun f => #(e ∪ f) ≤ 4

lemma mem_cluster : f ∈ cluster H e ↔ f ∈ H ∧ #(e ∪ f) ≤ 4 := mem_filter

lemma center (h : BES H) (p : e ∈ H) : e ∈ cluster H e :=
  mem_cluster.mpr ⟨p,by rw [union_idempotent,h.size p]; decide⟩

lemma cluster_pair (h : BES H) (p : e ∈ H)
    (a : f ∈ cluster H e) (b : g ∈ cluster H e) : #(e ∪ (f ∪ g)) ≤ 5 := by
  have t := card_union_add_card_inter (e ∪ f) (e ∪ g)
  have u := card_le_card (show e ⊆ (e ∪ f) ∩ (e ∪ g) from
    subset_inter subset_union_left subset_union_left)
  have v : (e ∪ f) ∪ (e ∪ g) = e ∪ (f ∪ g) := by ext; simp; tauto
  rw [v] at t
  rw [h.size p] at u
  have := (mem_cluster.mp a).2
  have := (mem_cluster.mp b).2
  omega

lemma cluster_small (h : BES H) (p : e ∈ H) : #(cluster H e) ≤ 3 := by
  by_contra! l
  obtain ⟨a,b,c,d,ha,hb,hc,hd,sep⟩ := three_lt_card_iff.mp l
  have left := cluster_pair h p ha hb
  have right := cluster_pair h p hc hd
  have t := card_union_add_card_inter (e ∪ (a ∪ b)) (e ∪ (c ∪ d))
  have u := card_le_card (show e ⊆ (e ∪ (a ∪ b)) ∩ (e ∪ (c ∪ d)) from
    subset_inter subset_union_left subset_union_left)
  rw [h.size p] at u
  have v := (h.wide (mem_cluster.mp ha).1 (mem_cluster.mp hb).1
    (mem_cluster.mp hc).1 (mem_cluster.mp hd).1 sep).trans (card_le_card
      (show (a ∪ b) ∪ (c ∪ d) ⊆ (e ∪ (a ∪ b)) ∪ (e ∪ (c ∪ d)) from
        union_subset_union subset_union_right subset_union_right))
  omega

#print axioms center
#print axioms cluster_small
end Bounds1178
