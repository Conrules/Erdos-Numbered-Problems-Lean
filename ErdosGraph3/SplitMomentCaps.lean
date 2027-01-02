import ErdosGraph3.SplitMomentFrobenius

/-!
# Growth of caps along arbitrary duplications

A common logarithmic cap controls both vertex masses and the
kernel. Doubling a side multiplies this parameter by at most
two, regardless of the sizes of the underlying finite sets.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

variable {S : Type} [Fintype S] {w : S → ℝ}
  {M L E δ θ : ℝ}

namespace Net

variable (N : Net S)

structure Cap (N : Net S) (L : ℝ) : Prop where
  pos : 0 ≤ L
  first : ∀ s, ∑ i, N.μ s i ≤ exp L
  second : ∀ s, ∑ j, N.ν s j ≤ exp L
  bound : ∀ s i j, N.W s i j ≤ exp L

theorem square_sum {X : Type} [Fintype X] {a : X → ℝ}
    (p : ∀ i, 0 ≤ a i) (h : ∑ i, a i ≤ exp L) : ∑ ij, twice a ij ≤ exp (2*L) := by
  rw [two_mul,exp_add,Fintype.sum_prod_type]
  simp only [twice,← Finset.mul_sum,← Finset.sum_mul]
  exact mul_le_mul h h (sum_nonneg (fun i _ => p i)) (exp_pos _).le

variable {N}

omit [Fintype S] in
theorem Cap.increase (p : Cap N L) : exp L ≤ exp (2*L) :=
  exp_le_exp.mpr (by linarith [p.pos])

omit [Fintype S] in
theorem Cap.up (p : Cap N L) : Cap N.cols (2*L) := by
  refine ⟨by linarith [p.pos],fun s => (p.first s).trans p.increase,
    fun s => square_sum (N.right s) (p.second s),?_⟩
  intro s i j
  rw [two_mul,exp_add]
  exact mul_le_mul (p.bound s i j.1) (p.bound s i j.2) (N.pos _ _ _) (exp_pos _).le

omit [Fintype S] in
theorem Cap.down (p : Cap N L) : Cap N.rows (2*L) := by
  refine ⟨by linarith [p.pos],fun s => (p.second s).trans p.increase,
    fun s => square_sum (N.left s) (p.first s),?_⟩
  intro s i j
  rw [two_mul,exp_add]
  exact mul_le_mul (p.bound s j.1 i) (p.bound s j.2 i) (N.pos _ _ _) (exp_pos _).le

end Net

#print axioms Net.Cap.up
#print axioms Net.Cap.down
end Bounds562.Cubic
