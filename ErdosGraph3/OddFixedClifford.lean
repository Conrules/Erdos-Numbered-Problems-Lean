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
import ErdosGraph3.OddWordDiagonal
import ErdosGraph3.OddLocal

/-!
# Raw Clifford contractions

All vertex dependence stays in gA and gB. The index of a
Clifford generator is part of the letter in the expansion.
-/

namespace Bounds609.Fixed
open Matrix Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {k M : ℕ}
  {G : Fin k → SimpleGraph V} {p : ℝ} {lv : Fin k → V → ℝ}
  {Bs : Fin k → Fin M → V → ℝ}

def gen (_ : Fin k) (t : Fin M × V × Bool) :=
  (Gm (Fintype.equivFin V t.2.1))ᵀ

omit [DecidableEq V] in
theorem gen_norm (i : Fin k) (t : Fin M × V × Bool) : Bnd (gen i t) 1 := by
  rw [gen,Gm_transpose]
  intro v
  rw [Gm_dot,one_mul]

omit [DecidableEq V] in
theorem coeff_sq (i : Fin k) (x : V) :
    rr G p lv Bs i x = ∑ t, gB G p lv Bs i x t ^ 2 := by
  unfold rr
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  simp only [Fintype.sum_bool,gA,gB,Bool.not_true,Bool.not_false]
  ring

theorem edge
    (hn : ∀ i x, 0 < nn G p lv i x) (hp : 0 < p)
    (hB : ∀ i x y, (1 - p ^ 2) / p / (nn G p lv i x + nn G p lv i y) =
      ∑ j, Bs i j x * Bs i j y)
    (i : Fin k) {x y : V} (h : (G i).Adj x y) :
    PO G p lv i x * insertion gen (gA G p lv Bs) (gB G p lv Bs) i x y * PO G p lv i y =
      PO G p lv i x * PO G p lv i y := by
  rw [insertion, show (gen i : Fin M × V × Bool → _) =
    (fun t => (Gm (Fintype.equivFin V t.2.1))ᵀ) by rfl, sum_block hn hp hB i h]
  have hx := Proj_mul_Gam (ut G p lv i x) (nn G p lv i x) (hn i x) (nn_sq i x)
  have hy := Gam_mul_Proj (ut G p lv i y) (nn G p lv i y) (hn i y) (nn_sq i y)
  have hpos : 0 < nn G p lv i x + nn G p lv i y := add_pos (hn i x) (hn i y)
  rw [PO, PO, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hx,
    Matrix.mul_assoc, hy, Matrix.smul_mul, Matrix.mul_smul, ← add_smul, smul_smul,
    one_div_mul_cancel hpos.ne', one_smul]


theorem small_self
    (hB : ∀ i x y, (1 - p ^ 2) / p / (nn G p lv i x + nn G p lv i y) =
      ∑ j, Bs i j x * Bs i j y)
    (i : Fin k) (x : V)
    (ho : (∑ z, overlap (G i) p (lv i) x z ^ 2) ≤
      ((∑ z, (Fv (G i) p (lv i) true x z ^ 2 + Fv (G i) p (lv i) false x z ^ 2))/32)^2) :
    Bnd (insertion gen (gA G p lv Bs) (gB G p lv Bs) i x x)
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
  change Bnd (∑ t, (gA G p lv Bs i x t * gB G p lv Bs i x t) •
    (Gm (Fintype.equivFin V t.2.1))ᵀ) _
  rw [overlap_block hB i x]
  intro v
  have e : (Gam u *ᵥ v) ⬝ᵥ (Gam u *ᵥ v) = (∑ j, u j^2) * (v ⬝ᵥ v) := by
    rw [show (Gam u *ᵥ v) ⬝ᵥ (Gam u *ᵥ v) = v ⬝ᵥ (((Gam u)ᵀ * Gam u) *ᵥ v) by
      rw [← mulVec_mulVec,dotProduct_mulVec v (Gam u)ᵀ,vecMul_transpose],
      Gam_transpose,Gam_mul_self,smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul]
  exact e.le.trans (mul_le_mul_of_nonneg_right hs (dot_self_nonneg v))

#print axioms edge
#print axioms small_self
end
end Bounds609.Fixed
