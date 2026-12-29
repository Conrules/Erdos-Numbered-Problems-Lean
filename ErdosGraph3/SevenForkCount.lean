import ErdosGraph3.SevenForkExchange

/-!
# From common neighbours to the edge count

On summing the pair inequality, the transfer terms cancel.
The diagonal costs four times the edge count, and the remaining
exceptional payments cost at most twenty-four times that count.
-/

noncomputable section
namespace Bounds766.Fork
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {a b c d x y z u v w : V}

variable [Fintype V] {A B : Finset V}

lemma count_adj (G : SimpleGraph V) (x : V) :
    (∑ y, if G.Adj x y then 1 else 0) = D G x := by
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  rfl

lemma one_joint (G : SimpleGraph V) (x y : V) :
    #(joint G x y) = ∑ z, if G.Adj z x ∧ G.Adj z y then 1 else 0 := by
  have e : univ.filter (fun z => G.Adj z x ∧ G.Adj z y) = joint G x y := by
    ext z
    simp [adj_comm]
  rw [← sum_filter,e,sum_const,smul_eq_mul,mul_one]

lemma sum_joint (G : SimpleGraph V) :
    (∑ x, ∑ y, #(joint G x y)) = ∑ z, (D G z)^2 := by
  simp_rw [one_joint]
  have h (x : V) :
      (∑ y, ∑ z, if G.Adj z x ∧ G.Adj z y then 1 else 0) =
      ∑ z, if G.Adj z x then D G z else 0 := by
    rw [sum_comm]
    simp only [ite_and,Finset.sum_ite_irrel,count_adj,sum_const_zero]
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← sum_filter,sum_const,smul_eq_mul,sq]
  rfl

theorem degree_energy (no : ¬fork ⊑ G) :
    (∑ z, (D G z)^2) ≤ 3*(Fintype.card V)^2+14*G.edgeSet.ncard := by
  have h := sum_le_sum (s := univ) fun x _ =>
    sum_le_sum (s := univ) fun y _ => budget no x y
  simp only [sum_add_distrib,← Finset.mul_sum,count_adj,total_degree,
    sum_joint,balanced,sum_const,smul_eq_mul,card_univ] at h
  have diag : (∑ x, ∑ y, if x = y then 2*D G x else 0) = 4*G.edgeSet.ncard := by
    simp only [sum_ite_eq,mem_univ,if_true,← Finset.mul_sum,total_degree]
    ring
  linarith only [h,diag]

theorem quadratic (no : ¬fork ⊑ G) :
    4*G.edgeSet.ncard^2 ≤ 3*(Fintype.card V)^3+14*Fintype.card V*G.edgeSet.ncard := by
  have s := sq_sum_le_card_mul_sum_sq (s := univ) (f := D G)
  rw [total_degree,card_univ,Nat.cast_id,mul_pow] at s
  exact s.trans ((Nat.mul_le_mul_left _ (degree_energy no)).trans_eq (by ring))

open scoped ENat

theorem extremal_quadratic (n : ℕ) :
    4*(extremalNumber n fork)^2 ≤ 3*n^3+14*n*extremalNumber n fork := by
  obtain ⟨G,h,t⟩ := maximal_free n (H := fork) (by rw [fork_size]; decide)
  have b := quadratic (G := G) h
  rwa [Fintype.card_fin,t] at b

theorem ten_quadratic (n : ℕ) :
    4*((minExtremalNumber n 7 10).toNat)^2 ≤
      3*n^3+14*n*(minExtremalNumber n 7 10).toNat := by
  obtain ⟨H,_,e⟩ := minimum n (k := 7) (l := 10) (by decide)
  have le : extremalNumber n H ≤ extremalNumber n fork := by
    exact_mod_cast e.le.trans (by_pattern _ fork_size)
  rw [← e,ENat.toNat_natCast]
  have b := extremal_quadratic n
  rcases le_total (4*extremalNumber n H) (14*n) with t|t
  · nlinarith only [Nat.mul_le_mul_right (extremalNumber n H) t,Nat.zero_le (n^3)]
  obtain ⟨r,w⟩ := Nat.exists_eq_add_of_le le
  rw [w] at b
  nlinarith [Nat.mul_le_mul_right r t]

#print axioms sum_joint
#print axioms degree_energy
#print axioms quadratic
#print axioms extremal_quadratic
#print axioms ten_quadratic
end Bounds766.Fork
