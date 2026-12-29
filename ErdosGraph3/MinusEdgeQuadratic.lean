import ErdosGraph3.MinusEdgeExchange
import ErdosGraph3.SevenForkCount

/-!
# A quadratic upper bound for K₃,₃ minus an edge

The leading constant is 2/√7 for arbitrary hosts.
The error caused by the possible coincidence of the
two extra vertices is at most twelve times the number
of edges in the ordered pair sum.
-/

noncomputable section
namespace Bounds766.Missing
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {a b c x y z : V}

variable [Fintype V] {p q : V × V} {S : Finset V}

lemma all_code (G : SimpleGraph V) :
    (∑ p ∈ active G, code G p) + 2*G.edgeSet.ncard = ∑ x, (D G x)^2 := by
  have diag : (∑ p : V × V, if p.1 = p.2 then D G p.1 else 0) = 2*G.edgeSet.ncard := by
    simp only [Fintype.sum_prod_type,sum_ite_eq,mem_univ,if_true,total_degree]
  rw [active,sum_filter,← diag,← sum_add_distrib,← Fork.sum_joint,← Fintype.sum_prod_type
    (f := fun p : V × V => #(joint G p.1 p.2))]
  apply sum_congr rfl
  rintro ⟨x,y⟩ _
  by_cases h : x = y
  · subst y
    simp [joint,D]
  simp only [h,ne_eq,not_false_eq_true,true_and,if_false,add_zero]
  change (if 0 < code G (x,y) then code G (x,y) else 0) = code G (x,y)
  split <;> omega

lemma direct_bound (G : SimpleGraph V) :
    (∑ p ∈ active G, direct G p) ≤ 2*G.edgeSet.ncard := by
  apply (sum_le_sum_of_subset (subset_univ _)).trans
  simp only [direct,Fintype.sum_prod_type,Fork.count_adj,total_degree,le_refl]

lemma active_bound (G : SimpleGraph V) : #(active G) ≤ (Fintype.card V)^2 := by
  simpa only [card_univ,Fintype.card_prod,pow_two] using card_le_univ (active G)

theorem degree_sq (h : Avoid G) :
    7*(∑ x, (D G x)^2) ≤ 16*(Fintype.card V)^2+26*G.edgeSet.ncard := by
  linarith only [all_code G,sum_balance h,direct_bound G,active_bound G]

theorem quadratic (h : hole.Free G) :
    28*G.edgeSet.ncard^2 ≤ 16*(Fintype.card V)^3+26*Fintype.card V*G.edgeSet.ncard := by
  have s := sq_sum_le_card_mul_sum_sq (s := univ) (f := D G)
  rw [total_degree,card_univ,Nat.cast_id,mul_pow] at s
  have u := Nat.mul_le_mul_left (Fintype.card V) (degree_sq (avoid h))
  linarith only [u,s]

theorem extremal (n : ℕ) :
    28*(extremalNumber n hole)^2 ≤ 16*n^3+26*n*extremalNumber n hole := by
  obtain ⟨G,h,t⟩ := maximal_free n (H := hole) (by rw [hole_size]; decide)
  have w := quadratic h
  rwa [Fintype.card_fin,t] at w

#print axioms all_code
#print axioms degree_sq
#print axioms quadratic
#print axioms extremal
end Bounds766.Missing
