/-
Adapted for Lean 4.33 from the work of Cinna Davis and contributors.
https://itsdavis.com/solved-conjectures/results/erdos-609-short-odd-cycles/
https://github.com/1337isnot1337/solved-conjectures/blob/72c892f97425dbcf7a530ef2821029882df6e763/lean/Conjectures/Erdos609ShortOddCycles/Construction.lean
Upstream blob d4ec4a3147e41681cfda3ea6569fbc55f7e401ca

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
import ErdosGraph3.OddConstruction

/-!
# The diagonal product of the parity factors

The local uncompressed product is a single Clifford matrix in
the first block. Its squared norm is a sum of squared products
of the two parity weights, not the square of their sum.
-/

namespace Bounds609
open Matrix Finset

theorem bnd_corner {Ω Θ : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype Θ] [DecidableEq Θ]
    (M : Matrix Ω Ω ℝ) {s : ℝ} (hs : 0 ≤ s) (hm : Mᵀ * M = s • (1 : Matrix Ω Ω ℝ)) :
    Bnd (fromBlocks M 0 0 0 : Matrix (Ω ⊕ Θ) (Ω ⊕ Θ) ℝ) s := by
  let E : Matrix (Ω ⊕ Θ) (Ω ⊕ Θ) ℝ := fromBlocks 1 0 0 0
  let A : Matrix (Ω ⊕ Θ) (Ω ⊕ Θ) ℝ := fromBlocks M 0 0 0
  have he : Eᵀ = E := by simp [E,fromBlocks_transpose]
  have hi : E * E = E := by simp [E,fromBlocks_multiply]
  have ha : Aᵀ * A = s • E := by
    simp only [E,A,fromBlocks_transpose,fromBlocks_multiply,fromBlocks_smul,
      transpose_zero,Matrix.zero_mul,Matrix.mul_zero,add_zero,hm,smul_zero]
  intro v
  change (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ _
  have hv := bnd_proj he hi v
  rw [proj_dot he hi,one_mul] at hv
  calc
    _ = v ⬝ᵥ ((Aᵀ * A) *ᵥ v) := by
      rw [← mulVec_mulVec,dotProduct_mulVec v Aᵀ,vecMul_transpose]
    _ = s * (v ⬝ᵥ (E *ᵥ v)) := by rw [ha,smul_mulVec,dotProduct_smul,smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hv hs

variable {V : Type*} [Fintype V] [DecidableEq V] {k M : ℕ}
  {G : Fin k → SimpleGraph V} {p : ℝ} {lv : Fin k → V → ℝ}
  {Bs : Fin k → Fin M → V → ℝ}

noncomputable def overlap (H : SimpleGraph V) (p : ℝ) (w : V → ℝ) (x z : V) : ℝ :=
  2 * Fv H p w true x z * Fv H p w false x z

theorem overlap_block
    (hB : ∀ i x y, (1 - p ^ 2) / p / (nn G p lv i x + nn G p lv i y) =
      ∑ j, Bs i j x * Bs i j y)
    (i : Fin k) (x : V) :
    ∑ t, (gA G p lv Bs i x t * gB G p lv Bs i x t) • (Gm (Fintype.equivFin V t.2.1))ᵀ =
      Gam (fun j => ((1-p^2)/p / (nn G p lv i x + nn G p lv i x)) *
        overlap (G i) p (lv i) x ((Fintype.equivFin V).symm j)) := by
  rw [Gam_ut (fun z => ((1-p^2)/p / (nn G p lv i x + nn G p lv i x)) *
    overlap (G i) p (lv i) x z), Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type,Gm_transpose]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp_rw [← Finset.sum_smul]
  congr 1
  rw [hB,Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [Fintype.sum_bool, gA, gB, Bool.not_true, Bool.not_false, overlap]
  ring

theorem PP_mixed
    (hn : ∀ i x, 0 < nn G p lv i x)
    (hB : ∀ i x y, (1 - p ^ 2) / p / (nn G p lv i x + nn G p lv i y) =
      ∑ j, Bs i j x * Bs i j y)
    (i : Fin k) (x : V)
    (ho : (∑ z, overlap (G i) p (lv i) x z ^ 2) ≤
      ((∑ z, (Fv (G i) p (lv i) true x z ^ 2 + Fv (G i) p (lv i) false x z ^ 2))/32)^2) :
    Bnd (PP G p lv M i x * (AA G p lv Bs i x)ᵀ * BB G p lv Bs i x * PP G p lv M i x)
      ((rr G p lv Bs i x/32)^2) := by
  let b := (1-p^2)/p / (nn G p lv i x + nn G p lv i x)
  let o := overlap (G i) p (lv i) x
  let u := fun j => b * o ((Fintype.equivFin V).symm j)
  have hs : (∑ j, u j ^ 2) ≤ (rr G p lv Bs i x / 32) ^ 2 := by
    rw [rr_eq hB, ← Equiv.sum_comp (Fintype.equivFin V)]
    simp only [u, Equiv.symm_apply_apply, mul_pow, ← Finset.mul_sum]
    change b^2 * (∑ z, o z ^ 2) ≤ (b * _ / 32)^2
    rw [mul_div_assoc,mul_pow]
    exact mul_le_mul_of_nonneg_left ho (sq_nonneg _)
  rw [Matrix.mul_assoc (PP G p lv M i x), AA, BB, blk_tmul, overlap_block hB i x]
  have hp := bnd_proj (PP_transpose (M := M) hn i x) (PP_idem hn i x)
  have hg : (Gam u)ᵀ * Gam u = (∑ j, u j ^ 2) • (1 : Matrix _ _ ℝ) := by
    rw [Gam_transpose,Gam_mul_self]
  have hc := (bnd_corner (Θ := (Fin M × V × Bool) × (Fin (Fintype.card V) → Bool))
    (Gam u) (sum_nonneg fun _ _ => sq_nonneg _) hg).mono hs
  simpa only [one_mul,mul_one] using
    (hp.mul hc zero_le_one).mul hp (mul_nonneg zero_le_one (sq_nonneg _))

#print axioms PP_mixed
end Bounds609
