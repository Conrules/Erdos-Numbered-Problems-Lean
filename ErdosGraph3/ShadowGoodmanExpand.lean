import ErdosGraph3.ShadowGoodmanBound

/-!
# Edges, two-edge paths and triangles

The signed sum is n times the degree sum minus four
times the sum of squared degrees plus four times the
ordered triangle count.
-/

noncomputable section
namespace Bounds1178.Goodman
open Finset SimpleGraph Bounds810
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y z i : V}
  {L s : ℝ} {A B : Finset V} {g : V → V → ℝ} {k : ℕ}

def total (G : SimpleGraph V) := ∑ y, deg G y
def moment (G : SimpleGraph V) := ∑ y, (deg G y)^2
def triangles (G : SimpleGraph V) := ∑ y, inside G y

lemma total_eq (G : SimpleGraph V) : total G = weight G.Adj univ univ := by
  simp only [total,weight_sum,degreeIn,deg_sum]

lemma paths (G : SimpleGraph V) : ∑ y, weight G.Adj (nbr G y) univ = moment G := by
  have h (y : V) : weight G.Adj (nbr G y) univ =
      ∑ x, unitAt G.Adj x y * deg G x := by
    rw [weight_sum,nbr,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    rw [show degreeIn G.Adj univ x = deg G x from (deg_sum G x).symm]
    by_cases t : G.Adj x y
    · simp [unitAt,t,t.symm]
    · have u : ¬ G.Adj y x := fun q => t q.symm
      simp [unitAt,t,u]
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by rw [← sum_mul,← deg_sum,sq]

lemma expansion (G : SimpleGraph V) (y : V) :
    ∑ z, sign G y z * diff G y z =
      size V*deg G y - 2*weight G.Adj (nbr G y) univ -
        2*(deg G y)^2 + 4*inside G y := by
  have r : ∑ z, sign G y z * diff G y z =
      (∑ z, diff G y z) - 2*(∑ z ∈ nbr G y, diff G y z) := by
    rw [nbr,sum_filter,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    by_cases a : G.Adj y z <;> simp [sign,unitAt,a,sub_mul]
  rw [r,diff_sum,diff_sum,sign_sum,sign_sum,card_univ]
  unfold size deg inside
  ring

theorem identity (G : SimpleGraph V) :
    surplus G = size V*total G - 4*moment G + 4*triangles G := by
  simp only [surplus,expansion,sum_add_distrib,sum_sub_distrib,← mul_sum,paths]
  unfold total moment triangles
  ring

#print axioms total_eq
#print axioms paths
#print axioms expansion
#print axioms identity
end Bounds1178.Goodman
