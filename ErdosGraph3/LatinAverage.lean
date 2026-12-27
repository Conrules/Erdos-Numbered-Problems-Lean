import ErdosGraph3.LatinFill

/-!
# Block errors controlled by the sum of row distances

To approximate a cell by a constant, use each of its entries in
turn as the reference colour. The triangle inequality charges
one discrepancy on each axis. A modal colour does at least as
well as this average, also when there are ties.
-/

namespace Bounds811.Latin
open Finset
variable {V : Type*} {b : V → V → I} {d : ℕ} {U : I → Finset V} {L : I → I → I}

def clash (b : V → V → I) (x r y : V) : ℕ := if b x y = b r y then 0 else 1

def part (b : V → V → I) (U : I → Finset V) (i j : I) :=
  ∑ r ∈ U i, ∑ x ∈ U i, ∑ y ∈ U j, clash b x r y

private theorem trial (symm : ∀ x y, b x y = b y x)
    (u : Groups U d) (best : Top (entries b U) L) (i j : I) (r s : V) :
    gap (d^2) (entries b U) L i j ≤
      (∑ x ∈ U i, ∑ y ∈ U j, clash b x r y) + d*(∑ y ∈ U j, clash b y s r) := by
  let K := fun _ _ : I => b r s
  have p : gap (d^2) (entries b U) L i j ≤ gap (d^2) (entries b U) K i j :=
    Nat.sub_le_sub_left (best i j (b r s)) _
  rw [cell_cost u b K i j] at p
  refine p.trans ?_
  have q : ∀ x y, diff b x y (b r s) ≤ clash b x r y + clash b y s r := by
    intro x y
    unfold diff clash
    rw [symm y r,symm s r]
    split_ifs <;> grind
  have h := sum_le_sum (s := U i) fun x _ =>
    sum_le_sum (s := U j) fun y _ => q x y
  simp only [sum_add_distrib,sum_const,smul_eq_mul,u.size] at h
  exact h

theorem cell_average (symm : ∀ x y, b x y = b y x)
    (u : Groups U d) (best : Top (entries b U) L) (i j : I) :
    d*gap (d^2) (entries b U) L i j ≤ part b U i j + part b U j i := by
  by_cases hz : d = 0
  · simp [hz]
  have h := sum_le_sum (s := U i) fun r _ => sum_le_sum (s := U j) fun s _ =>
    trial symm u best i j r s
  simp only [sum_const,smul_eq_mul,u.size,sum_add_distrib,← mul_sum] at h
  have eq : (∑ r ∈ U i, ∑ s ∈ U j, ∑ y ∈ U j, clash b y s r) = part b U j i := by
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_comm
  rw [eq,← mul_add] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.pos_of_ne_zero hz)

theorem average (symm : ∀ x y, b x y = b y x)
    (u : Groups U d) (best : Top (entries b U) L) :
    d*price (d^2) (entries b U) L ≤ 2*∑ i, ∑ j, part b U i j := by
  have h := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    cell_average symm u best i j
  simp only [sum_add_distrib,← mul_sum] at h
  have eq : (∑ i, ∑ j, part b U j i) = ∑ i, ∑ j, part b U i j := sum_comm
  rw [eq,← two_mul] at h
  exact h

#print axioms average
end Bounds811.Latin
