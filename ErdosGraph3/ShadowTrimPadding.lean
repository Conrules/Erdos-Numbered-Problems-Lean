import ErdosGraph3.ShadowManyUpper

/-!
# Padding a small configuration up to k edges

At any vertex of degree at least k, an incident subfamily
of at most k edges has deficit at most k−3. Each extra
edge through this vertex costs at most r−1 new vertices.
-/

noncomputable section
namespace Bounds1178.Trim
open Finset Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H E F : Finset (Finset V)} {h k κ n r a b d : ℕ}
  {e f g j D : Finset V} {i x y z u v : V} {p q : V × V}
  {ε δ : ℝ}

lemma in_union (p : e ∈ F) (q : x ∈ e) : x ∈ F.biUnion id :=
  mem_biUnion.mpr ⟨e,p,q⟩

lemma union_incident (p : x ∈ D) (q : x ∈ e) : #(D ∪ e) + 1 ≤ #D + #e := by
  have u : 0 < #(D ∩ e) := card_pos.mpr ⟨x,mem_inter.mpr ⟨p,q⟩⟩
  have t := card_union_add_card_inter D e
  omega

lemma padding (s : Sparse H h (κ+3)) (p : F ⊆ H) (q : #F ≤ κ+3)
    (w : x ∈ F.biUnion id) (z : κ+3 ≤ #(links H x)) :
    #F*(h+1)+1 ≤ #(F.biUnion id)+κ := by
  have y : κ+3-#F ≤ #(links H x \ F) :=
    (Nat.sub_le_sub_right z _).trans (le_card_sdiff _ _)
  obtain ⟨T,m,c⟩ := exists_subset_card_eq y
  have u : F ∪ T ⊆ H := by
    refine union_subset p ?_
    intro e l
    exact (mem_filter.mp (mem_sdiff.mp (m l)).1).1
  have t : #F + #T = κ+3 := by omega
  have v : Disjoint F T := disjoint_left.mpr (fun _ f g => (mem_sdiff.mp (m g)).2 f)
  have j := s.wide u ((card_union_of_disjoint v).trans t)
  rw [union_biUnion] at j
  have i : #(F.biUnion id ∪ T.biUnion id) ≤ #(F.biUnion id) + #T*(h+1) := by
    apply extend_many
    intro e l
    obtain ⟨g,o⟩ := mem_filter.mp (mem_sdiff.mp (m l)).1
    have r := union_incident w o
    rw [s.shape.size g] at r
    omega
  rw [← t, Nat.add_mul] at j
  rw [Nat.mul_add, Nat.mul_one] at i ⊢
  omega

#print axioms union_incident
#print axioms padding
end Bounds1178.Trim
