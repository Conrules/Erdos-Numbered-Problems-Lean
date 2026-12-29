import ErdosGraph3.SparseSetGlobal

/-!
# A nonuniform independent set bound

The initial cost is the sum of δ^|A| over the hyperedges A.
It can be paid before selecting an independent set. This form
allows a direct application of linearity of expectation.
-/

noncomputable section
namespace Bounds766.Occupancy
open Finset
open scoped Classical

variable {X : Type*} {U S I A B P : Finset X}
  {H T : Finset (Finset X)} {v u x y : X} {R : ℕ} {δ L : ℝ}

lemma small_exp (l : 1 ≤ L) : Real.exp (-L) ≤ 1/2 := by
  rw [Real.exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp L])

theorem Sparse.extract (p : Sparse U H R) (r : 1 ≤ R) (l : 16*(R:ℝ) ≤ L)
    (e : Real.exp (-L) = δ) :
    ∃ I ⊆ U, Free H I ∧ (#U:ℝ)*L*δ ≤
      22*R*L*#I + 16*R*(∑ A ∈ H, δ^#A) := by
  have c : 1 ≤ (R:ℝ) := by exact_mod_cast r
  have t : 1 ≤ L := by linarith
  obtain ⟨I,m,f,h⟩ := p.balance e (by linarith) (e ▸ small_exp t)
  refine ⟨I,m,f,?_⟩
  have d : 1 ≤ R*L := one_le_mul_of_one_le_of_one_le c t
  have a := (Real.exp_pos _).trans_eq e
  simp only [energy,sdiff_empty] at h
  linarith only [h,mul_le_mul_of_nonneg_right d (Nat.cast_nonneg (α := ℝ) #I),
    mul_le_mul_of_nonneg_right l (show 0 ≤ #U*δ by positivity)]

theorem Sparse.independent_set (p : Sparse U H R) (r : 1 ≤ R) (l : 16*(R:ℝ) ≤ L)
    (e : Real.exp (-L) = δ)
    (cost : 32*R*(∑ A ∈ H, δ^#A) ≤ (#U:ℝ)*L*δ) :
    ∃ I ⊆ U, Free H I ∧ #U*δ ≤ 44*(R:ℝ)*#I := by
  obtain ⟨I,m,f,h⟩ := p.extract r l e
  have t : 0 < L := by linarith [show 1 ≤ (R:ℝ) by exact_mod_cast r]
  exact ⟨I,m,f,(mul_le_mul_iff_left₀ t).mp (by linarith only [cost,h])⟩

#print axioms Sparse.extract
#print axioms Sparse.independent_set
end Bounds766.Occupancy
