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
import ErdosGraph3.OddConstruction
import ErdosGraph3.OddCauchy
import ErdosGraph3.OddParity
import ErdosGraph3.OddSample

/-!
# The new row estimate and the half-rank obstruction

The reciprocal sampling rule gives a total ratio at most (21/4)k.
This replaces the dyadic level argument. The matrix part uses the
finite Cauchy elimination and the strengthened cost threshold 1/6.
-/

namespace Bounds609
open SimpleGraph Finset Sample
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

def burden (G : Fin k → SimpleGraph V) (p : ℝ) (w : Fin k → V → ℝ)
    (i : Fin k) (x : V) : ℝ :=
  (∑ z, (Fv (G i) p (w i) true x z ^ 2 +
    Fv (G i) p (w i) false x z ^ 2)) / nn G p w i x

theorem ratio_frame {p : ℝ} {w : Fin k → V → ℝ}
    (G : Fin k → SimpleGraph V)
    (cover : ∀ x y, x ≠ y → ∃ i, (G i).Adj x y)
    (hp : 0 < p) (hβ : 0 ≤ (1-p^2)/p)
    (hn : ∀ i x, 0 < nn G p w i x)
    (hcost : ∀ x, (1-p^2)/p * (∑ i, burden G p w i x) ≤ 1/3) :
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
  have cost (x : V) : ∑ i, rr G p w A i x ≤ 1/6 := by
    have he (i : Fin k) : rr G p w A i x = (β/2) * burden G p w i x := by
      rw [rr_eq factor,burden,← two_mul]
      unfold β
      ring
    simp_rw [he]
    rw [← mul_sum]
    unfold β
    linarith only [hcost x]
  have h := card_le_of_factorization (ι := Fin k) (I := Idx V (Fintype.card V))
    (fun i x y => (G i).Adj x y) cover (OmS V (Fintype.card V))
    (by simp [OmS]) (PP G p w (Fintype.card V)) (AA G p w A) (BB G p w A)
    (rr G p w A) (PP_transpose hn) (PP_idem hn) (PP_supp hn) (PP_trace hn)
    (fun i x y a => PP_edge hn hp factor i a) bnd_AA bnd_BB rr_nonneg cost
  simpa using h

theorem beyond_binary [Nonempty V] (hk : 14 ≤ k) (hN : Fintype.card V = 2^k+1)
    (G : Fin k → SimpleGraph V)
    (cover : ∀ x y, x ≠ y → ∃ i, (G i).Adj x y)
    {T : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hδ : 2 * p^(2*T) * ((7 * Fintype.card V : ℕ):ℝ)^2 ≤ 1/50)
    (hβ : (1-p^2)/p ≤ 10 / (159*k)) :
    ∃ i v, ∃ c : (G i).Walk v v, c.IsCycle ∧ Odd c.length ∧ c.length ≤ 2*T := by
  by_contra hc
  let L := 7 * Fintype.card V
  have hl : 0 < L := by unfold L; rw [hN]; positivity
  have hno (i : Fin k) (v : V) (c : (G i).Walk v v) (a : c.IsCycle) (b : Odd c.length) :
      2*T < c.length := lt_of_not_ge fun d => hc ⟨i,v,c,a,b,d⟩
  let μ := fun i => envelope (G i) p
  obtain ⟨ξ,hξ⟩ := select_denominators (L := L) hk hN rfl μ
    (fun _ _ _ => Real.sqrt_nonneg _) (fun i x => zero_lt_one.trans_le (envelope_self _ _ _))
  let w := fun i => Bounds609.inverse (ξ i)
  have hrow (i : Fin k) (x : V) : 0 < nn G p w i x ∧
      (49/50)^2 * burden G p w i x ≤ 4/3 * score (μ i x) (ξ i) + 1/2 := by
    exact energy_bound hp hp1 (hno i) hl hδ x (ξ i) (Real.sqrt_nonneg _)
      (Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _))
  have hn : 0 ≤ (1-p^2)/p := div_nonneg (by nlinarith) hp.le
  have kpos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hcost (x : V) : (1-p^2)/p * (∑ i, burden G p w i x) ≤ 1/3 := by
    have H := sum_le_sum (s := univ) fun i _ => (hrow i x).2
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at H
    have he : (∑ i, burden G p w i x) ≤ 21/4*k := by linarith only [H,hξ x,kpos]
    refine (mul_le_mul_of_nonneg_left he hn).trans
      ((mul_le_mul_of_nonneg_right hβ (by positivity)).trans ?_)
    field_simp
    norm_num
  have h := ratio_frame G cover hp hn (fun i x => (hrow i x).1) hcost
  omega

#print axioms ratio_frame
#print axioms beyond_binary
end
end Bounds609
