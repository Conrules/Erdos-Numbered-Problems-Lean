import ErdosGraph3.FanPathLevels

/-!
# A weight for each directed incidence

The weights are 2 for a sole mark at the centre, 3 for a
double mark and 2√3 otherwise. The two directed incidences
of an edge have combined weight at least 2+2√3. Their
products at a common centre will be charged to the pairs
of endpoints.
-/

noncomputable section
namespace Bounds766.Fan
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  {x y z u v w a b c d i j : V} {t q : ℕ} {S R : Finset V}

open Real

def topWeight : ℝ := 2*√3

def rate : ℝ := 2+topWeight

lemma top_bounds : 3 < topWeight ∧ topWeight < 4 ∧ topWeight^2 = 12 := by
  have a := sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have b := sqrt_nonneg 3
  unfold topWeight
  constructor
  · nlinarith
  constructor <;> nlinarith

lemma rate_pos : 0 < rate := by unfold rate; linarith [top_bounds.1]

def weight (G : SimpleGraph V) (t : ℕ) (x y : V) : ℝ :=
  if (row G t y x).Nonempty then
    if (row G t x y).Nonempty then 3 else 2
  else topWeight

lemma weight_bounds (G : SimpleGraph V) (t : ℕ) (x y : V) :
    2 ≤ weight G t x y ∧ weight G t x y ≤ topWeight := by
  unfold weight
  split_ifs <;> constructor <;> linarith [top_bounds.1]

lemma edge_rate (G : SimpleGraph V) (t : ℕ) (x y : V) :
    rate ≤ weight G t x y + weight G t y x := by
  unfold weight rate
  split_ifs <;> linarith [top_bounds.1,top_bounds.2.1]

lemma at_most (G : SimpleGraph V) (t : ℕ) (x y z : V) :
    weight G t x y * weight G t x z ≤ 12 := by
  obtain ⟨_,h⟩ := weight_bounds G t x y
  obtain ⟨v,w⟩ := weight_bounds G t x z
  refine (mul_le_mul h w (by linarith) (by linarith [top_bounds.1])).trans_eq ?_
  rw [← sq,top_bounds.2.2]

lemma price_two (a : (row G t y x).Nonempty) (b : (row G t z x).Nonempty)
    (k : (row G t x y).Nonempty → (row G t x z).Nonempty → False) :
    weight G t x y * weight G t x z ≤ 6 := by
  simp only [weight,if_pos a,if_pos b]
  split_ifs <;> norm_num
  grind

lemma price_three (a : (row G t y x).Nonempty) (b : (row G t z x).Nonempty)
    (m : ¬(row G t x y).Nonempty) (n : ¬(row G t x z).Nonempty) :
    weight G t x y * weight G t x z ≤ 4 := by
  rw [weight,if_pos a,if_neg m,weight,if_pos b,if_neg n]
  norm_num

#print axioms edge_rate
#print axioms at_most
#print axioms price_two
#print axioms price_three
end Bounds766.Fan
