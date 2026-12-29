import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential weights on independent sets of nonuniform hypergraphs

A tool for the lower bounds in Erdős 766. We adapt the weighted
independent set idea of Verstraete and Wilson, Independent sets
in hypergraphs, arXiv:2409.19908. Here the edges may have
different sizes and the hypotheses control a sum of powers in
place of a maximum degree. We work with finite sums throughout.
-/

noncomputable section
namespace Bounds766.Occupancy
open Finset
open scoped Classical

variable {X : Type*} {U S I A B P : Finset X}
  {H T : Finset (Finset X)} {v u x y : X} {R : ℕ} {δ L : ℝ}

def Free (H : Finset (Finset X)) (I : Finset X) : Prop := ∀ A ∈ H, ¬ A ⊆ I

def energy (δ : ℝ) (H : Finset (Finset X)) (I : Finset X) :=
  ∑ A ∈ H, δ ^ #(A \ I)

def term (δ : ℝ) (A I : Finset X) :=
  if A ⊆ I then 0 else Real.exp (-(δ ^ #(A \ I)))

def weight (δ : ℝ) (H : Finset (Finset X)) (I : Finset X) :=
  ∏ A ∈ H, term δ A I

def link (H : Finset (Finset X)) (v : X) := H.filter (v ∈ ·)

structure Sparse (U : Finset X) (H : Finset (Finset X)) (R : ℕ) : Prop where
  inside : ∀ ⦃A⦄, A ∈ H → A ⊆ U
  small : ∀ ⦃A⦄, A ∈ H → 2 ≤ #A ∧ #A ≤ R
  separate : ∀ ⦃v A B⦄, A ∈ link H v → B ∈ link H v → A ≠ B →
    ∀ ⦃x⦄, x ∈ A → x ≠ v → ∀ ⦃y⦄, y ∈ B → y ≠ v →
    ∀ ⦃S⦄, S ∈ H → x ∈ S → y ∉ S

@[simp] lemma mem_link : A ∈ link H v ↔ A ∈ H ∧ v ∈ A := mem_filter

lemma term_nonneg (δ : ℝ) (A I : Finset X) : 0 ≤ term δ A I := by
  unfold term
  split <;> positivity

lemma weight_nonneg (δ : ℝ) (H : Finset (Finset X)) (I : Finset X) :
    0 ≤ weight δ H I := prod_nonneg fun _ _ => term_nonneg ..

lemma weight_free (δ : ℝ) (h : Free H I) :
    weight δ H I = Real.exp (-energy δ H I) := by
  rw [energy,← sum_neg_distrib,Real.exp_sum]
  exact prod_congr rfl fun A u => if_neg (h A u)

lemma no_weight (δ : ℝ) (h : ¬ Free H I) : weight δ H I = 0 := by
  unfold Free at h
  push Not at h
  obtain ⟨A,t,a⟩ := h
  exact prod_eq_zero t (if_pos a)

lemma Sparse.empty (p : Sparse U H R) : Free H ∅ := by
  intro A h e
  have := p.small h
  have c := card_le_card e
  rw [card_empty] at c
  omega

def factor (δ : ℝ) (A I : Finset X) :=
  if #(A \ I) = 1 then 0 else Real.exp (δ ^ #(A \ I) - δ ^ (#(A \ I)-1))

def rate (δ : ℝ) (H : Finset (Finset X)) (v : X) (I : Finset X) :=
  ∏ A ∈ link H v, factor δ A I

lemma factor_nonneg (δ : ℝ) (A I : Finset X) : 0 ≤ factor δ A I := by
  unfold factor
  split <;> positivity

lemma factor_le_one (a : 0 ≤ δ) (b : δ ≤ 1) (A I : Finset X) :
    factor δ A I ≤ 1 := by
  rw [factor]
  split
  · exact zero_le_one
  exact Real.exp_le_one_iff.mpr (sub_nonpos.mpr
    (pow_le_pow_of_le_one a b (Nat.sub_le _ _)))

lemma rate_nonneg (δ : ℝ) (H : Finset (Finset X)) (v : X) (I : Finset X) :
    0 ≤ rate δ H v I := prod_nonneg fun _ _ => factor_nonneg ..

lemma rate_le_one (a : 0 ≤ δ) (b : δ ≤ 1) (H : Finset (Finset X)) (v : X) (I : Finset X) :
    rate δ H v I ≤ 1 := prod_le_one (fun _ _ => factor_nonneg ..)
      (fun _ _ => factor_le_one a b ..)

#print axioms weight_free
#print axioms no_weight
#print axioms factor_le_one
#print axioms rate_le_one
end Bounds766.Occupancy
