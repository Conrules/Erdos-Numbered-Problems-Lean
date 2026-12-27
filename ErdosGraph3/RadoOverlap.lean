import ErdosGraph3.RadoPart

/-!
# Intersection sizes for two draws from the same law

For every point x, apply (p(x) - δ)² ≥ 0 to its inclusion probability.
Working with unnormalised real weights avoids all divisions. In the
application to #112 the random sets are the available portions of
one side after sampling an independent set on the other.
-/

noncomputable section
namespace Bounds112.HardCore
open Finset Real
open scoped Classical
variable {V ι : Type}

def through (F : ι → Finset V) (S : Finset ι) (w : ι → ℝ) (x : V) :=
  ∑ i ∈ S, if x ∈ F i then w i else 0

theorem through_sum (F : ι → Finset V) (S : Finset ι) (w : ι → ℝ)
    (B : Finset V) (h : ∀ i ∈ S, F i ⊆ B) :
    ∑ x ∈ B, through F S w x = ∑ i ∈ S, w i * #(F i) := by
  unfold through
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have f : B.filter (· ∈ F i) = F i := by
    ext x
    exact mem_filter.trans ⟨And.right,fun m => ⟨h i hi m,m⟩⟩
  rw [← sum_filter, f, sum_const, nsmul_eq_mul, mul_comm]

theorem through_square (F : ι → Finset V) (S : Finset ι) (w : ι → ℝ) (x : V) :
    through F S w x ^ 2 =
    through (fun p : ι × ι => F p.1 ∩ F p.2) (S ×ˢ S) (fun p => w p.1 * w p.2) x := by
  unfold through
  rw [sq, sum_mul_sum, sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases a : x ∈ F i <;> by_cases b : x ∈ F j <;> simp [a,b]

theorem overlap_bound (F : ι → Finset V) (S : Finset ι) (w : ι → ℝ)
    (B : Finset V) (h : ∀ i ∈ S, F i ⊆ B) (c : ℝ) :
    2*c * (∑ i ∈ S, w i * #(F i)) - c^2 * #B ≤
    ∑ p ∈ S ×ˢ S, w p.1 * w p.2 * (#(F p.1 ∩ F p.2) : ℝ) := by
  have e := sum_le_sum (s := B) (fun x _ => show
      2*c*through F S w x - c^2 ≤ through F S w x ^ 2 by
    linarith only [sq_nonneg (through F S w x - c)])
  have d : ∀ p ∈ S ×ˢ S, F p.1 ∩ F p.2 ⊆ B :=
    fun _ hp => inter_subset_left.trans (h _ (mem_product.mp hp).1)
  simp_rw [through_square] at e
  rw [sum_sub_distrib, ← mul_sum, through_sum F S w B h, sum_const,
    nsmul_eq_mul, mul_comm (#B : ℝ), through_sum _ _ _ B d] at e
  exact e

#print axioms overlap_bound
end Bounds112.HardCore
