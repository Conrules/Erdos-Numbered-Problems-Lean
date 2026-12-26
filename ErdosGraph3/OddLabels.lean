/-
Adapted for Lean 4.33 from the work of Cinna Davis and contributors.
https://itsdavis.com/solved-conjectures/results/erdos-609-short-odd-cycles/
https://github.com/1337isnot1337/solved-conjectures/blob/72c892f97425dbcf7a530ef2821029882df6e763/lean/Conjectures/Erdos609ShortOddCycles/Labels.lean
Upstream blob 8b3c0b8014ce5ca75a744bbbc6322b0e8deae364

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
import ErdosGraph3.OddGraph
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field

/-!
# Erdős 609: signed labels

Section 3 and the scalar part of Section 4 of `results/erdos-609-short-odd-cycles/PROOF.md`,
for one colour class `G` and the parameter `p` (so that `q = p²`).

* `pw G p b x z = p^{d_b(x,z)}` (zero if there is no walk of parity `b`);
* `pf G p b x z = s(d_b(x,z)) p^{d_b(x,z)}`;
* `mu G p x z = max(pw false, pw true)`, the square root of the larger summand of `b_{xz}`;
* `uv G p lv x z = X_z (q^{d_+} - q^{d_-})` and `Fv G p lv b x z = (lv z) s(d_b) q^{d_b/2}`,
  with `X_z = (lv z)²`.

`uv_edge` is the identity `u_x(z) + u_y(z) = β (f_+(x,z) f_-(y,z) + f_-(x,z) f_+(y,z))`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Bounds609

open Finset SimpleGraph

section Labels

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (p : ℝ) (lv : V → ℝ)

open Classical in
/-- `p^{d_b(x,z)}`, or `0` if `z` is not reachable from `x` by a walk of parity `b`. -/
noncomputable def pw (b : Bool) (x z : V) : ℝ := if PR G b x z then p ^ pd G b x z else 0

open Classical in
/-- `s(d_b(x,z)) p^{d_b(x,z)}`, or `0`. -/
noncomputable def pf (b : Bool) (x z : V) : ℝ :=
  if PR G b x z then sgn (pd G b x z) * p ^ pd G b x z else 0

/-- `max(p^{d_+(x,z)}, p^{d_-(x,z)})`. -/
noncomputable def mu (x z : V) : ℝ := max (pw G p false x z) (pw G p true x z)

/-- The signed label `u_x(z) = X_z (p^{2 d_+(x,z)} - p^{2 d_-(x,z)})`, `X_z = (lv z)²`. -/
noncomputable def uv (x z : V) : ℝ := (lv z) ^ 2 * (pw G p false x z ^ 2 - pw G p true x z ^ 2)

/-- `f_b(x,z) = (lv z) s(d_b(x,z)) p^{d_b(x,z)}`. -/
noncomputable def Fv (b : Bool) (x z : V) : ℝ := lv z * pf G p b x z

variable {G p}

theorem pf_sq (b : Bool) (x z : V) : pf G p b x z ^ 2 = pw G p b x z ^ 2 := by
  unfold pf pw
  split_ifs
  · rw [mul_pow, sq (sgn _), sgn_mul_self, one_mul]
  · rfl

theorem Fv_sq (b : Bool) (x z : V) :
    Fv G p lv b x z ^ 2 = (lv z) ^ 2 * pw G p b x z ^ 2 := by
  rw [Fv, mul_pow, pf_sq]

theorem pw_nonneg (hp : 0 ≤ p) (b : Bool) (x z : V) : 0 ≤ pw G p b x z := by
  unfold pw; split_ifs <;> positivity

theorem pw_le_one (hp : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) (x z : V) : pw G p b x z ≤ 1 := by
  unfold pw; split_ifs
  · exact pow_le_one₀ hp hp1
  · exact zero_le_one

theorem mu_nonneg (hp : 0 ≤ p) (x z : V) : 0 ≤ mu G p x z :=
  le_max_of_le_left (pw_nonneg hp _ _ _)

theorem mu_self (hp : 0 ≤ p) (hp1 : p ≤ 1) (x : V) : mu G p x x = 1 := by
  have h0 : pw G p false x x = 1 := by
    obtain ⟨h1, h2⟩ := PR_self (G := G) x
    simp [pw, h1, h2]
  rw [mu, h0]
  exact max_eq_left (pw_le_one hp hp1 _ _ _)

/-- The scalar identity along an edge. -/
theorem pw_edge (hp : 0 < p) {x y : V} (h : G.Adj x y) (z : V) :
    pw G p false x z ^ 2 - pw G p true y z ^ 2 =
      (1 - p ^ 2) / p * (pf G p false x z * pf G p true y z) := by
  by_cases hx : PR G false x z
  · have hy : PR G true y z := (PR_adj (b := false) h).mp hx
    have hde := pd_adj (b := false) h hx
    simp only [Bool.not_false] at hde
    have e1 := (pd_spec hx).1
    have e2 := (pd_spec hy).1
    simp only [pw, pf, hx, hy, ite_true]
    rw [sq_sub_sq hp e1 e2 hde]
    ring
  · have hy : ¬ PR G true y z := fun hy => hx ((PR_adj (b := false) h).mpr hy)
    simp [pw, pf, hx, hy]

theorem uv_edge (hp : 0 < p) {x y : V} (h : G.Adj x y) (z : V) :
    uv G p lv x z + uv G p lv y z = (1 - p ^ 2) / p *
      (Fv G p lv true x z * Fv G p lv false y z + Fv G p lv false x z * Fv G p lv true y z) := by
  have h1 := pw_edge hp h z
  have h2 := pw_edge hp h.symm z
  unfold uv Fv
  linear_combination (lv z) ^ 2 * h1 + (lv z) ^ 2 * h2

/-- Without odd cycles of length at most `2T`, one of the two distances exceeds `T`. -/
theorem pw_small (hp : 0 ≤ p) (hp1 : p ≤ 1) {T : ℕ}
    (hno : ∀ v (c : G.Walk v v), c.IsCycle → Odd c.length → 2 * T < c.length) (x z : V) :
    pw G p false x z ^ 2 ≤ p ^ (2 * T) ∨ pw G p true x z ^ 2 ≤ p ^ (2 * T) := by
  have key : ∀ b, PR G b x z → T ≤ pd G b x z → pw G p b x z ^ 2 ≤ p ^ (2 * T) := by
    intro b hb hT
    simp only [pw, hb, ite_true]
    rw [← pow_mul, mul_comm]
    exact pow_le_pow_of_le_one hp hp1 (by omega)
  by_cases h0 : PR G false x z
  · by_cases h1 : PR G true x z
    · have := pd_sum_gt hno h0 h1
      by_cases hT : T ≤ pd G false x z
      · exact Or.inl (key false h0 hT)
      · exact Or.inr (key true h1 (by omega))
    · right; simp only [pw, h1, ite_false]; nlinarith [pow_nonneg hp (2 * T)]
  · left; simp only [pw, h0, ite_false]; nlinarith [pow_nonneg hp (2 * T)]

end Labels

end Bounds609
