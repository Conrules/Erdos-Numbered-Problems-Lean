/-
Adapted for Lean 4.33 from the work of Cinna Davis and contributors.
https://itsdavis.com/solved-conjectures/results/erdos-609-short-odd-cycles/
https://github.com/1337isnot1337/solved-conjectures/blob/72c892f97425dbcf7a530ef2821029882df6e763/lean/Conjectures/Erdos609ShortOddCycles/Main.lean
Upstream blob 6148d4dd89f525f76196812b56b36ed8c3e61e73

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
import ErdosGraph3.OddFixedClifford
import ErdosGraph3.OddFixedKernel
import ErdosGraph3.OddFrame
import ErdosGraph3.OddLocalMass

/-!
# Applying the fixed-matrix dimension criterion to the graph labels

Both parities are used. The total charged burden may now be
4/5 at each vertex before the final division by two.
-/

namespace Bounds609.Fixed
open SimpleGraph Finset Sample
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

theorem fixed_frame {p : ℝ} {w : Fin k → V → ℝ}
    (G : Fin k → SimpleGraph V)
    (cover : ∀ x y, x ≠ y → ∃ i, (G i).Adj x y)
    (hp : 0 < p) (hβ : 0 ≤ (1-p^2)/p)
    (hn : ∀ i x, 0 < nn G p w i x)
    (ho : ∀ i x, (∑ z, overlap (G i) p (w i) x z ^ 2) ≤
      ((∑ z, (Fv (G i) p (w i) true x z ^ 2 + Fv (G i) p (w i) false x z ^ 2))/32)^2)
    (hcost : ∀ x, (1-p^2)/p * (∑ i, burden G p w i x) ≤ 4/5) :
    Fintype.card V ≤ 2^k := by
  obtain ⟨B,hB⟩ := cauchy_factor_all (nn G p w) hn
  let β := (1-p^2)/p
  let A := fun i j x => Real.sqrt β * B i j x
  have factor (i : Fin k) (x y : V) :
      (1-p^2)/p / (nn G p w i x + nn G p w i y) = ∑ j, A i j x * A i j y := by
    rw [div_eq_mul_one_div, hB, Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    change β * (B i j x * B i j y) = Real.sqrt β * B i j x * (Real.sqrt β * B i j y)
    rw [mul_mul_mul_comm (Real.sqrt β) _ (Real.sqrt β),Real.mul_self_sqrt hβ]
  have cost (x : V) : ∑ i, rr G p w A i x ≤ 2/5 := by
    have he (i : Fin k) : rr G p w A i x = (β/2) * burden G p w i x := by
      rw [rr_eq factor,burden,← two_mul]
      unfold β
      ring
    simp_rw [he]
    rw [← mul_sum]
    unfold β
    linarith only [hcost x]
  have h := card_le (PO G p w)
    (fun i x => Proj_transpose _ _) (PO_idem hn) (fun i x => Proj_trace _ _)
    gen (gA G p w A) (gB G p w A) gen_norm coeff_sq
    (fun i x => small_self factor i x (ho i x))
    (fun x y h => by
      obtain ⟨i,hi⟩ := cover x y h
      exact ⟨i,edge hn hp factor i hi⟩) cost
  simpa using h

#print axioms fixed_frame
end
end Bounds609.Fixed
