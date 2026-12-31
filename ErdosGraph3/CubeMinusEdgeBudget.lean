import ErdosGraph3.CubeMinusEdgeWalks

/-!
# Two upper estimates for the number of walks

The first estimate applies without any control of the
degrees. The second one isolates the cost of triangles,
with the factor two coming from the two ends of a walk.
-/

noncomputable section
namespace Bounds766.EdgeCube
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {x y z u v w a b c d i j k l p q r s : V} {A B S T U : Finset V}

variable [Fintype V]

def second (G : SimpleGraph V) := ∑ x, (D G x)^2

def triSum (G : SimpleGraph V) := ∑ x, D G x * link G x x

lemma same_link (G : SimpleGraph V) (x : V) : link G x x ≤ (D G x)^2 := by
  rw [sq]
  exact arcs_bound fun a _ => into_le G a (ns G x)

lemma walk_budget (P : V → V → ℕ)
    (h : ∀ ⦃x y⦄, x ≠ y → link G x y ≤ P x y + P y x) :
    walks G ≤ 2*(∑ x, ∑ y, P x y) + second G := by
  have f (x y : V) :
      link G x y ≤ P x y + P y x + if x = y then (D G x)^2 else 0 := by
    by_cases e : x = y
    · subst y
      rw [if_pos rfl]
      exact (same_link G x).trans (Nat.le_add_left _ _)
    simpa only [if_neg e,add_zero] using h e
  have p := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => f x y
  simp only [walk_sum,sum_add_distrib,sum_ite_eq,mem_univ,if_true] at p
  rw [sum_comm (f := fun x y => P y x)] at p
  unfold second
  omega

lemma degree_max (G : SimpleGraph V) (x : V) : D G x ≤ Fintype.card V :=
  card_le_univ _

lemma second_bound (G : SimpleGraph V) : second G ≤ Fintype.card V * volume G := by
  rw [second,volume,Finset.mul_sum]
  exact sum_le_sum fun x _ => by rw [sq]; exact Nat.mul_le_mul_right _ (degree_max G x)

theorem rough (no : ¬cutCube ⊑ G) :
    walks G ≤ 13*Fintype.card V*volume G := by
  have r := walk_budget (G := G) (fun x _ => 6*D G x)
    fun _ _ xy => (crude_link no xy).trans_eq (Nat.left_distrib ..)
  simp only [sum_const,smul_eq_mul,card_univ,← Finset.mul_sum] at r
  have q := second_bound G
  unfold volume at *
  linarith only [r,q]

lemma all_loss (no : ¬cutCube ⊑ G) :
    ∑ x, ∑ y, loss G x y ≤ second G + triSum G + 375*(Fintype.card V)^2 := by
  have p (x : V) : ∑ y, (if G.Adj x y then D G x else 0) = (D G x)^2 := by
    rw [← sum_filter,sum_const,smul_eq_mul,sq]
    rfl
  simp only [loss,sum_add_distrib,p,triangle_total,← Finset.mul_sum]
  unfold second triSum
  linarith only [bad_sum no]

theorem fine (no : ¬cutCube ⊑ G) :
    walks G ≤ 2*Fintype.card V*volume G + 3*second G + 2*triSum G + 750*(Fintype.card V)^2 := by
  have h (x y : V) (xy : x ≠ y) :
      link G x y ≤ D G x + loss G x y + (D G y + loss G y x) := by
    have := link_bound no xy
    omega
  have r := walk_budget (G := G) (fun x y => D G x + loss G x y) h
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_univ,← Finset.mul_sum] at r
  unfold volume
  linarith only [r,all_loss no]

#print axioms same_link
#print axioms walk_budget
#print axioms rough
#print axioms fine
end Bounds766.EdgeCube
