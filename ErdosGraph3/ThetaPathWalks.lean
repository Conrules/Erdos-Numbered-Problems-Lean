import ErdosGraph3.ThetaPathLight
import ErdosGraph3.SevenForkCount

/-!
# Regrouping three-edge walks by their second internal vertex

A condition on the initial vertex and the second internal
vertex does not affect the final step. We count the first two
steps in both orders.
-/

noncomputable section
namespace Bounds766.Theta
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y a b u v : V}
  {t n k l m : ℕ} {S T : Finset (V × V)} {p q : V × V}

variable [Fintype V]

def cost (G : SimpleGraph V) (P : V → V → Prop) (x y a b : V) : ℕ :=
  if Walk3 G x y a b ∧ P x b then 1 else 0

def walks (G : SimpleGraph V) (P : V → V → Prop) :=
  ∑ x, ∑ y, ∑ a, ∑ b, cost G P x y a b

def prefixCount (G : SimpleGraph V) (P : V → V → Prop) (b : V) :=
  ∑ x, ∑ a, if G.Adj x a ∧ G.Adj b a ∧ P x b then (1 : ℕ) else 0

theorem walks_eq (G : SimpleGraph V) (P : V → V → Prop) :
    walks G P = ∑ b, D G b * prefixCount G P b := by
  have w (x y a b : V) : cost G P x y a b =
      if G.Adj b y then (if G.Adj x a ∧ G.Adj b a ∧ P x b then 1 else 0) else 0 := by
    rw [cost,← ite_and]
    simp only [Walk3,adj_comm,and_left_comm,and_comm]
  have f (x y : V) : (∑ a, ∑ b, cost G P x y a b) =
      ∑ b, ∑ a, cost G P x y a b := sum_comm
  have g (x : V) : (∑ y, ∑ b, ∑ a, cost G P x y a b) =
      ∑ b, ∑ y, ∑ a, cost G P x y a b := sum_comm
  unfold walks
  simp_rw [f,g]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  unfold prefixCount
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  simp only [w,Finset.sum_ite_irrel,sum_const_zero]
  rw [← sum_filter,sum_const,smul_eq_mul]
  rfl

lemma prefix_last (G : SimpleGraph V) (P : V → V → Prop) (b : V) :
    prefixCount G P b = ∑ a ∈ ns G b, #((ns G a).filter (fun x => P x b)) := by
  unfold prefixCount
  rw [sum_comm,ns,sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases e : G.Adj b a
  · simp only [e,true_and,if_true]
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one,ns,filter_filter]
    simp only [adj_comm]
  simp [e]

lemma prefix_first (G : SimpleGraph V) (P : V → V → Prop) (b : V) :
    prefixCount G P b = ∑ x, if P x b then #(joint G x b) else 0 := by
  apply sum_congr rfl
  intro x _
  by_cases e : P x b
  · simp only [e,and_true,if_true]
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    congr 1
    ext
    simp
  simp [e]

def weight (G : SimpleGraph V) := ∑ b, ∑ a ∈ ns G b, D G b * D G a

theorem total_walks (G : SimpleGraph V) : walks G (fun _ _ => True) = weight G := by
  simp only [walks_eq,prefix_last,filter_true,weight,Finset.mul_sum,D]

#print axioms walks_eq
#print axioms prefix_last
#print axioms prefix_first
#print axioms total_walks
end Bounds766.Theta
