import ErdosGraph3.PlaneMeanBase

/-!
# Weights supported on subsets

Two finite product identities encode an exponential weight
on the sampled points in U and the requirement that every
point in T be sampled.
-/

noncomputable section
namespace Bounds1159.Sample
open Finset Filter Real
open scoped Classical

variable {P : Type} [Fintype P] {p t x a b : ℝ}
  {S T U : Finset P} {f g : Finset P → ℝ}

def mask (U : Finset P) (a : ℝ) (x : P) := if x ∈ U then a else 1

omit [Fintype P] in
lemma active (S U : Finset P) (a : ℝ) :
    ∏ x ∈ S, mask U a x = a^(U ∩ S).card := by
  unfold mask
  rw [← prod_filter,prod_const]
  congr 2
  ext p
  simp [and_comm]

lemma inactive (S T : Finset P) :
    ∏ x ∈ Sᶜ, mask T 0 x = if T ⊆ S then 1 else 0 := by
  by_cases h : T ⊆ S
  · rw [if_pos h]
    exact prod_eq_one fun x e => if_neg (fun b => (mem_compl.mp e) (h b))
  rw [if_neg h]
  obtain ⟨x,a,b⟩ := not_subset.mp h
  exact prod_eq_zero (mem_compl.mpr b) (if_pos a)

lemma full (U : Finset P) (a : ℝ) :
    ∏ x, mask U a x = a^U.card := by rw [active,inter_univ]
#print axioms active
#print axioms inactive
#print axioms full
end Bounds1159.Sample
