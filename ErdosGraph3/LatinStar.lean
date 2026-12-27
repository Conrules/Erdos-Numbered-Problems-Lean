import ErdosGraph3.LatinAverage
import ErdosGraph3.LatinDiagonal

/-!
# Partitioning by the colour from a given vertex

For each centre p, sum the distances between rows ending in the
same colour at p. Only positions different from p are used, with
the omitted star moved onto the diagonal. The estimate includes
the contribution of actual rainbow bicliques.
-/

noncomputable section
namespace Bounds811.Latin
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {c : V → V → I} {d : ℕ}

def star (c : V → V → I) (p : V) (i : I) : Finset V :=
  univ.filter fun x => x ≠ p ∧ c x p = i

theorem around_star (h : Balanced c d) (p : V) : Around (star c p) p d := by
  constructor
  · constructor
    · intro i
      have e : star c p i = univ.filter fun x => p ≠ x ∧ c p x = i := by
        ext x
        simp only [star,mem_filter,h.symm x p,ne_comm (a := x) (b := p)]
      rw [e]
      convert h.degree p i using 3
    · intro i _ j _ ne
      rw [Function.onFun,disjoint_left]
      intro x a b
      exact ne ((mem_filter.mp a).2.2.symm.trans (mem_filter.mp b).2.2)
  · ext x
    simp [star]

def same (c : V → V → I) (x r p : V) := x ≠ p ∧ r ≠ p ∧ c x p = c r p

def distance (c : V → V → I) (x r p : V) : ℕ :=
  ∑ y ∈ univ.erase p, clash (fill c p) x r y

def pay (c : V → V → I) (x r p : V) : ℕ :=
  if same c x r p then distance c x r p else 0

def budget (c : V → V → I) (p : V) : ℕ := ∑ r, ∑ x, pay c x r p

private theorem same_row (h : Balanced c d) (p r : V) (i : I)
    (hr : r ∈ star c p i) :
    (∑ j, ∑ x ∈ star c p i, ∑ y ∈ star c p j, clash (fill c p) x r y) =
      ∑ x, pay c x r p := by
  obtain ⟨_,ne,rfl⟩ := mem_filter.mp hr
  rw [sum_comm]
  have e (x : V) : (∑ j, ∑ y ∈ star c p j, clash (fill c p) x r y) =
      distance c x r p := (around_star h p).sum _
  simp only [e]
  unfold star
  rw [sum_filter]
  exact sum_congr rfl fun x _ => by
    unfold pay same
    split_ifs <;> grind

theorem budget_eq (h : Balanced c d) (p : V) :
    (∑ i, ∑ j, part (fill c p) (star c p) i j) = budget c p := by
  have e (i : I) : (∑ j, part (fill c p) (star c p) i j) =
      ∑ r ∈ star c p i, ∑ x, pay c x r p := by
    unfold part
    rw [sum_comm]
    exact sum_congr rfl fun r hr => same_row h p r i hr
  simp only [e]
  rw [(around_star h p).sum,budget,← sum_erase_add _ _ (mem_univ p)]
  simp [pay,same]

theorem local_density (h : Balanced c d) (p : V) :
    2*d^6 ≤ totalCopies c + 2*d^3 * (budget c p + d^2) := by
  let U := star c p
  obtain ⟨L,best⟩ := choose_top (entries (fill c p) U)
  have a := diagonal_bound h (around_star h p) best
  have b := average (fill_symm h p) (around_star h p).toGroups best
  rw [budget_eq h] at b
  linarith only [a,Nat.mul_le_mul_left (d^3) b]

theorem local_necessary (h : Balanced c d) (p : V) (no : ∀ x y, ¬ RainbowAt c x y) :
    d^3 ≤ budget c p + d^2 := by
  have a := local_density h p
  have b : totalCopies c = 0 := by
    by_contra! q
    obtain ⟨x,y,hxy⟩ := rainbow_of_total (Nat.pos_of_ne_zero q)
    exact no x y hxy
  by_cases e : d = 0
  · simp [e]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*d^3 by positivity)
  linarith only [a,b]

#print axioms local_density
#print axioms local_necessary
end Bounds811.Latin
