import ErdosGraph3.ShadowTriangle

/-!
# A finite form of the signed Goodman inequality: notation

The sign matrix is the all-ones matrix minus twice the
adjacency matrix. It has entries ±1. Cut G L asks that
the sum of this matrix on every rectangle be at least −L.
The mixed product diff is degree minus twice codegree.
-/

noncomputable section
namespace Bounds1178.Goodman
open Finset SimpleGraph Bounds810
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y z i : V}
  {L s : ℝ} {A B : Finset V} {g : V → V → ℝ} {k : ℕ}

def sign (G : SimpleGraph V) (y z : V) : ℝ := 1 - 2*unitAt G.Adj y z

def Cut (G : SimpleGraph V) (L : ℝ) : Prop :=
  ∀ A B : Finset V, -L ≤ ∑ y ∈ A, ∑ z ∈ B, sign G y z

omit [Fintype V] in
lemma sign_abs (G : SimpleGraph V) (y z : V) : |sign G y z| = 1 := by
  unfold sign unitAt
  split <;> norm_num

omit [Fintype V] in
lemma sign_sum (G : SimpleGraph V) (A B : Finset V) :
    ∑ y ∈ A, ∑ z ∈ B, sign G y z = (#A:ℝ)*#B - 2*weight G.Adj A B := by
  simp [sign,sum_sub_distrib,weight_sum,degreeIn,← mul_sum]

omit [Fintype V] in
lemma cut_of (a : ∀ A B : Finset V, 2*weight G.Adj A B ≤ (#A:ℝ)*#B + L) :
    Cut G L := by
  intro A B
  rw [sign_sum]
  linarith only [a A B]

def row (G : SimpleGraph V) (x y z : V) : ℝ := unitAt G.Adj x y * sign G x z

def diff (G : SimpleGraph V) (y z : V) : ℝ := ∑ x, row G x y z

lemma diff_sum (G : SimpleGraph V) (y : V) (B : Finset V) :
    ∑ z ∈ B, diff G y z = ∑ x ∈ nbr G y, ∑ z ∈ B, sign G x z := by
  unfold diff
  rw [sum_comm,nbr,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases a : G.Adj x y
  · simp [row,unitAt,a,a.symm]
  · have b : ¬ G.Adj y x := fun t => a t.symm
    simp [row,unitAt,a,b]

lemma diff_abs (G : SimpleGraph V) (y z : V) :
    |diff G y z| ≤ Fintype.card V := by
  have a (x : V) : |row G x y z| ≤ 1 := by
    rw [row,abs_mul,sign_abs,mul_one,unitAt]
    split <;> norm_num
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun x _ => a x)).trans
    (by simp))

#print axioms sign_abs
#print axioms sign_sum
#print axioms cut_of
#print axioms diff_sum
#print axioms diff_abs
end Bounds1178.Goodman
