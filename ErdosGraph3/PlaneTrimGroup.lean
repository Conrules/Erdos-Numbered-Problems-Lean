import ErdosGraph3.PlaneTrimWitness
import ErdosGraph3.PlaneTrimTails
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Probability of a fixed certificate

All d trace points must be selected. At least
d e np − d − d² additional sampled points must lie in
the union outside the block. Jointly bounding these two
requirements retains the crucial factor p^d.
-/

noncomputable section
namespace Bounds1159
open Finset Filter Real
open scoped Classical

variable {P L : Type} {A : L → Finset P} {i j : L} {S T : Finset P}
  {U : Finset L} {m n k d q : ℕ} {p t r x y z : ℝ}

variable [Fintype L]

lemma Family.groups_bound (h : Family A n) (i : L) (d : ℕ) :
    (groups A i d).card ≤ (n^2)^d := by
  refine (card_filter_le _ _).trans ?_
  rw [card_powersetCard,card_univ]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left h.count d)

variable [Fintype P]
open Sample

lemma Family.one_group (h : Family A n) (a : 0 ≤ p) (b : p ≤ 1)
    (u : U ∈ groups A i d) :
    chance p (witness A i (cap n p) U) ≤
      p^d * exp (d+(d:ℝ)^2-d*(n*p)) := by
  obtain ⟨c,j,f⟩ := mem_groups.mp u
  have t := tail (E := witness A i (cap n p) U) a b (separate A i U)
    (x := U.card * cap n p - U.card - (U.card:ℝ)^2) (t := 1) (by
      intro S w
      refine ⟨w.1,?_⟩
      rw [one_mul]
      exact h.many j (fun l v => mem_high.mp (w.2 v)))
  rw [c,f] at t
  have g : ((outside A i U).card:ℝ) ≤ (d:ℝ)*n := by
    have l := h.outside_card i U
    rw [c] at l
    exact_mod_cast l
  have o : 0 ≤ exp 1 - 1 := sub_nonneg.mpr (one_le_exp_iff.mpr zero_le_one)
  refine t.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
  refine (sub_le_sub_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right g a) o) _).trans ?_
  unfold cap
  exact le_of_eq (by ring)
#print axioms Family.groups_bound
#print axioms Family.one_group
end Bounds1159
