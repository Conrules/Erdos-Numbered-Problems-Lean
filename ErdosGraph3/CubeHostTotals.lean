import ErdosGraph3.CubeHostPrice

/-!
# Summing the correction for internal pairs

Each related pair of distinct selected fibres costs
two units of ordered incidence. A loop costs exactly two
regardless of the size of the fibre.
-/

noncomputable section
namespace Bounds576.Host
open Finset SimpleGraph Bounds567.Cube Bounds766.EdgeCube
open scoped Classical

variable {V U : Type*} [Fintype V] {G : SimpleGraph V} {A B : Finset V}
  {f : V → U} {i j k l : U} {a b c x y z : V}

variable [Fintype U] {S : Finset U} {R : U → U → Prop}
  {n q d : ℕ}

omit [Fintype U] in
lemma diagonal (R : U → U → Prop) (S : Finset U) (i j : U) :
    cost R S i j + (if j = i then flag S i * mark R i i else 0) =
    (if j = i then 2*mark R i i else 0) + flag S i * flag S j * mark R i j := by
  by_cases b : j = i
  · subst j
    by_cases t : i ∈ S <;> simp [cost,flag,t]
  simp [cost,b]

lemma flagged (S : Finset U) (g : U → ℕ) : (∑ i, flag S i * g i) = ∑ i ∈ S, g i := by
  simp [flag,ite_mul]

lemma ordered (R : U → U → Prop) (S : Finset U) :
    (∑ i, ∑ j, flag S i * flag S j * mark R i j) = insideSum R S := by
  simp only [mul_assoc,flagged,← Finset.mul_sum]
  rw [sum_comm]
  rfl

def selectedLoops (R : U → U → Prop) (S : Finset U) := ∑ i ∈ S, mark R i i

lemma bill_eq (R : U → U → Prop) (S : Finset U) :
    bill R S + selectedLoops R S = 2*loops R + insideSum R S := by
  have e := sum_congr (s₁ := univ) rfl fun i _ =>
    sum_congr (s₁ := univ) rfl fun j _ => diagonal R S i j
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,← Finset.mul_sum,flagged,ordered] at e
  exact e

lemma selected_le (R : U → U → Prop) (S : Finset U) :
    selectedLoops R S ≤ loops R := sum_le_sum_of_subset (subset_univ S)

lemma total_volume (R : U → U → Prop) (S : Finset U) :
    (∑ i, ∑ j, volume R S i j) = 4*(∑ i, count R i) + 4*(∑ i ∈ S, count R i) := by
  simp only [volume,sum_add_distrib]
  rw [sum_comm (f := fun i j => 2*(flag S j * mark R j i))]
  simp only [← Finset.mul_sum,count,flagged]
  omega

#print axioms ordered
#print axioms bill_eq
#print axioms selected_le
#print axioms total_volume
end Bounds576.Host
