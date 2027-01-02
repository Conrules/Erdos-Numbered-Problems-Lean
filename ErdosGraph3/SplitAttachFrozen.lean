import ErdosGraph3.SplitAttachRefresh

/-!
# Retention of an arbitrary local mark under pair deletion

A mark may involve any chosen set of leaves together with the centre.
All other factors are erased at the stated multiplier and sharp cost.
The estimate still permits an external mask on the full list.
-/

noncomputable section
namespace Bounds562.Star.Attach
open Finset SimpleGraph Real
open scoped Classical

open Split Copies

variable {X V J Y : Type} [Fintype X] [Fintype V] [Fintype J] [Fintype Y]
  {μ : Law V} {σ : Law X} {a b c d e M H R L η ε δ : ℝ} {n k : ℕ}
  {F : X → V → ℝ} {P : X → Prop} {B : J → X → V → Prop}

variable {I : Type} [Fintype I] [DecidableEq I] {S : I → Law X}
  {K G U : (I → X) → V → ℝ} {D : Finset I} {w : ℝ}

variable {F₀ : I → X → V → ℝ} {E : Finset I}

omit [Fintype X] [Fintype V] in
theorem frozen (F₀ : I → X → V → ℝ) (E : Finset I) (x y : I → X) :
    block F₀ E (Graph.refresh (univ \ E) x y) = block F₀ E x := by
  funext v
  apply prod_congr rfl
  intro i hi
  simp [Graph.refresh,hi]

omit [Fintype X] [Fintype V] in
theorem erase_factors (F₀ : I → X → V → ℝ) (E : Finset I) (x y : I → X) (v : V) :
    kernel F₀ (Graph.refresh (univ \ E) x y) v =
      block F₀ (univ \ E) y v * block F₀ E x v := by
  unfold kernel
  rw [← prod_sdiff (subset_univ E),← frozen F₀ E x y]
  unfold block
  congr 1
  refine prod_congr rfl ?_
  intro i hi
  simp only [Graph.refresh,if_pos hi]

theorem complement_test (p : 0 ≤ δ) (l : δ ≤ L)
    (u : ∀ i x v, 0 ≤ F₀ i x v ∧ F₀ i x v ≤ exp L)
    (r : ∀ i, Rectangle μ (S i) (F₀ i) (1+δ) (exp (-H)))
    (M₀ : (I → X) → V → ℝ) (v : ∀ x t, 0 ≤ M₀ x t ∧ M₀ x t ≤ 1)
    (keep : ∀ x y, M₀ (Graph.refresh (univ \ E) x y) = M₀ x)
    (nI : Fintype.card I = n) :
    Compare (productLaw S)
      (z μ (fun x t => kernel F₀ x t * M₀ x t))
      (z μ (fun x t => block F₀ E x t * M₀ x t))
      (exp (n*δ)) 0 (n*exp (n*L-H)) := by
  let D := univ \ E
  have a := exact_kernel μ S F₀ (p.trans l) l u r E
  have j := exact_kernel μ S F₀ (p.trans l) l u r D
  have g (x : I → X) (t : V) :
      0 ≤ block F₀ E x t * M₀ x t ∧ block F₀ E x t * M₀ x t ≤ exp (E.card*L) :=
    ⟨mul_nonneg (a.values x t).1 (v x t).1,
      (mul_le_of_le_one_right (a.values x t).1 (v x t).2).trans (a.values x t).2⟩
  have size : (D.card:ℝ) + E.card = n := by
    rw [← Nat.cast_add]
    exact congrArg Nat.cast ((card_sdiff_add_card_eq_card (subset_univ E)).trans
      (card_univ.trans nI))
  have q : (D.card:ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) E.card]
  have err : (D.card:ℝ) * exp (D.card*L-H) * exp (E.card*L) ≤ n * exp (n*L-H) := by
    rw [mul_assoc,← exp_add,show (D.card:ℝ)*L-H+E.card*L = n*L-H by
      linear_combination L * size]
    exact mul_le_mul_of_nonneg_right q (exp_pos _).le
  have h := refresh (U := fun x t => kernel F₀ x t * M₀ x t)
    (D := univ \ E) (G := fun x t => block F₀ E x t * M₀ x t)
    (j.test.weaken (exp_le_exp.mpr (mul_le_mul_of_nonneg_right q p)) le_rfl)
    (exp_pos _).le g (by intro x y; rw [frozen,keep])
    (by intro x y t; rw [erase_factors,keep,mul_assoc])
  exact fun Q => (h Q).trans (add_le_add le_rfl err)

#print axioms erase_factors
#print axioms complement_test
end Bounds562.Star.Attach
