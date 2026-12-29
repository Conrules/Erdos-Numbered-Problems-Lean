import ErdosGraph3.JoinThetaDecompose

/-!
# The four-walk trace in two orders

At an oriented edge xy the charge is the number of choices
for the other two vertices of a closed walk of length four.
Regroup by opposite vertices to get the sum of squared
codegrees, including diagonal terms.
-/

noncomputable section
namespace Bounds766.Join
open Finset SimpleGraph Bounds766.Squares Bounds766.Theta
open scoped Classical

variable {V : Type*} {G J : SimpleGraph V} {x y u v i j : V}
  {t n k l m s : ℕ} {A B U W : Finset V}

variable [Fintype V]

abbrev arcs (G : SimpleGraph V) := box G univ univ

def second (G : SimpleGraph V) := ∑ x, D G x ^ 2
def fourth (G : SimpleGraph V) := ∑ x, ∑ y, #(joint G x y)^2

lemma arc_size (G : SimpleGraph V) : #(arcs G) = 2*G.edgeSet.ncard := by
  have z := box_total G (fun _ _ => (1 : ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at z
  exact z.trans (total_degree G)

lemma from_left (G : SimpleGraph V) :
    ∑ p ∈ arcs G, D G p.1 = second G := by
  rw [box_total G (fun x _ => D G x)]
  simp [sum_const,smul_eq_mul,D,second,sq]

lemma from_right (G : SimpleGraph V) :
    ∑ p ∈ arcs G, D G p.2 = second G := by
  rw [arcs,box_flip G _ _ (fun _ y => D G y)]
  exact from_left G

theorem edge_products (G : SimpleGraph V) :
    ∑ p ∈ arcs G, D G p.1*D G p.2 = ∑ b, ∑ x, D G b * #(joint G x b) := by
  rw [arcs,box_total G (fun x y => D G x*D G y)]
  change weight G = _
  rw [← total_walks,walks_eq]
  simp only [prefix_first,if_true,Finset.mul_sum]

lemma row_codegrees (G : SimpleGraph V) (x y : V) :
    charge G x y = ∑ b ∈ ns G y, #(joint G x b) := by
  rw [charge,← count_box,sum_comm]
  apply sum_congr rfl
  intro b _
  have w : (ns G x).filter (fun a => G.Adj a b) = joint G x b := by
    ext a
    simp [adj_comm]
  rw [show (∑ a ∈ ns G x, Leaf.indicator G a b) =
    ∑ a ∈ ns G x, if G.Adj a b then 1 else 0 from rfl,← sum_filter,
    sum_const,smul_eq_mul,mul_one,w]

lemma charge_row (G : SimpleGraph V) (x : V) :
    ∑ y ∈ ns G x, charge G x y = ∑ b, #(joint G x b)^2 := by
  simp_rw [row_codegrees]
  have w (y : V) : (∑ b ∈ ns G y, #(joint G x b)) =
      ∑ b, if G.Adj y b then #(joint G x b) else 0 := by rw [ns,sum_filter]
  simp_rw [w]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  have h : (ns G x).filter (fun y => G.Adj y b) = joint G x b := by
    ext y
    simp [adj_comm]
  rw [← sum_filter,sum_const,smul_eq_mul,h,sq]

theorem total_charge (G : SimpleGraph V) :
    ∑ p ∈ arcs G, charge G p.1 p.2 = fourth G := by
  rw [arcs,box_total G (charge G)]
  exact sum_congr rfl fun x _ => charge_row G x

#print axioms arc_size
#print axioms edge_products
#print axioms total_charge
end Bounds766.Join
