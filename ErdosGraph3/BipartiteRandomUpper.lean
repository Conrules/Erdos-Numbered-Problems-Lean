import ErdosGraph3.BipartiteRandomWeight

/-!
# The generating function summed over all colourings

A common row set of size s leaves n−s potential columns.
Sum over subsets of those columns, then over colours and rows.
-/

noncomputable section
namespace Bounds558.Sample
open Finset SimpleGraph Real
open scoped Classical

variable {V I E : Type} {A B : Finset V} {n m k s t j : ℕ} {z x y a b c : ℝ}

variable [Fintype V] [Fintype I]

lemma total (A : Finset V) (i : I) (p : 0 ≤ z) :
    ∑ f, weight A i z f ≤ (Fintype.card (Paint V I):ℝ)*
      (1+z/(Fintype.card I:ℝ)^#A)^(Fintype.card V - #A) := by
  unfold weight
  rw [sum_comm]
  have d : #(univ \ A) = Fintype.card V - #A := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
  rw [←d,←expansion,Finset.mul_sum]
  refine sum_le_sum fun B h => piece i p ?_
  exact disjoint_left.mpr fun x a b => (mem_sdiff.mp (mem_powerset.mp h b)).2 a

def score (s : ℕ) (z : ℝ) (f : Paint V I) :=
  ∑ A ∈ powersetCard s (univ : Finset V), ∑ i : I, weight A i z f

theorem estimate (p : 0 ≤ z) (s : ℕ) :
    ∑ f : Paint V I, score s z f ≤ (Fintype.card (Paint V I):ℝ)*
      ((Fintype.card I:ℝ)*(Fintype.card V).choose s*
        (1+z/(Fintype.card I:ℝ)^s)^(Fintype.card V - s)) := by
  let x := (Fintype.card (Paint V I):ℝ)*(1+z/(Fintype.card I:ℝ)^s)^(Fintype.card V-s)
  have u (A : Finset V) (e : A ∈ powersetCard s univ) :
      ∑ f : Paint V I, ∑ i : I, weight A i z f ≤ ∑ _i : I, x := by
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    unfold x
    simpa only [(mem_powersetCard.mp e).2] using total A i p
  unfold score
  rw [sum_comm]
  refine (sum_le_sum u).trans ?_
  rw [sum_const,sum_const,card_powersetCard,card_univ,nsmul_eq_mul,nsmul_eq_mul,card_univ]
  unfold x
  exact le_of_eq (by ring)

#print axioms total
#print axioms estimate
end Bounds558.Sample
