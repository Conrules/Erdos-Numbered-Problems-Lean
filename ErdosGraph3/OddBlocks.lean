/-
Adapted for Lean 4.33 from the work of Cinna Davis and contributors.
https://itsdavis.com/solved-conjectures/results/erdos-609-short-odd-cycles/
https://github.com/1337isnot1337/solved-conjectures/blob/72c892f97425dbcf7a530ef2821029882df6e763/lean/Conjectures/Erdos609ShortOddCycles/Blocks.lean
Upstream blob 716af1cd7bc0ded51927e315487f0796a0b5bc8f

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
import ErdosGraph3.OddTensor

/-!
# Erdős 609: block maps into the auxiliary space

The maps `A_x`, `B_x` of Section 4 of `results/erdos-609-short-odd-cycles/PROOF.md` send
the space `ℝ^Ω` to an auxiliary space indexed by `Θ × Ω`, with components
`g(t) Q_t v`.  We realize them as matrices on `Ω ⊕ Θ × Ω` (`blk g Q`), compute their
norm bound (`bnd_blk`) and the products `blkᵀ * blk` (`blk_tmul`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Bounds609

open Matrix Finset

variable {Ω Θ : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype Θ] [DecidableEq Θ]

/-- The block map `v ↦ (g t • Q t v)_t`, from the `Ω` part to the `Θ × Ω` part. -/
def blk (g : Θ → ℝ) (Q : Θ → Matrix Ω Ω ℝ) : Matrix (Ω ⊕ Θ × Ω) (Ω ⊕ Θ × Ω) ℝ :=
  fromBlocks 0 0 (Matrix.of fun (q : Θ × Ω) ω' => g q.1 * Q q.1 q.2 ω') 0

theorem bnd_blk (g : Θ → ℝ) (Q : Θ → Matrix Ω Ω ℝ)
    (hQ : ∀ t v, (Q t *ᵥ v) ⬝ᵥ (Q t *ᵥ v) = v ⬝ᵥ v) : Bnd (blk g Q) (∑ t, g t ^ 2) := by
  intro v
  set w : Ω → ℝ := fun ω => v (Sum.inl ω)
  have hmv : blk g Q *ᵥ v = Sum.elim (0 : Ω → ℝ) (fun q : Θ × Ω => g q.1 * (Q q.1 *ᵥ w) q.2) := by
    funext a
    rcases a with ω | ⟨t, ω⟩
    · simp [blk, mulVec, dotProduct, Fintype.sum_sum_type]
    · simp only [blk, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, of_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
        Sum.elim_inr, w]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  have hvv : w ⬝ᵥ w ≤ v ⬝ᵥ v := by
    simp only [dotProduct, Fintype.sum_sum_type, w]
    have : 0 ≤ ∑ q : Θ × Ω, v (Sum.inr q) * v (Sum.inr q) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    linarith
  rw [hmv]
  have hsum : Sum.elim (0 : Ω → ℝ) (fun q : Θ × Ω => g q.1 * (Q q.1 *ᵥ w) q.2) ⬝ᵥ
      Sum.elim 0 (fun q : Θ × Ω => g q.1 * (Q q.1 *ᵥ w) q.2) = (∑ t, g t ^ 2) * (w ⬝ᵥ w) := by
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_add, Sum.elim_inr, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    have := hQ t w
    simp only [dotProduct] at this
    rw [← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum]
  exact mul_le_mul_of_nonneg_left hvv (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem blk_tmul (g h : Θ → ℝ) (Q : Θ → Matrix Ω Ω ℝ) :
    (blk g Q)ᵀ * blk h (fun _ => 1) = fromBlocks (∑ t, (g t * h t) • (Q t)ᵀ) 0 0 0 := by
  simp only [blk, fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add]
  congr 1
  ext ω ω'
  simp only [mul_apply, transpose_apply, of_apply, Fintype.sum_prod_type, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, one_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

end Bounds609
