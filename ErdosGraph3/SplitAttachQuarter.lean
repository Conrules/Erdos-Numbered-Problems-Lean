import ErdosGraph3.SplitAttachSchedule

/-!
# A set of common admissible future values

In the one-role case the weighted estimate also gives an actual
leaf tuple whose compatible future values have substantial measure
in the original law. The dependence on the pair cap is explicit.
-/

noncomputable section
namespace Bounds562.Star.Attach
open Finset SimpleGraph Real
open scoped Classical

open Split Copies

variable {X V J Y : Type} [Fintype X] [Fintype V] [Fintype J] [Fintype Y]
  {μ : Law V} {σ : Law X} {a b c d e M H R L η ε δ : ℝ} {n k : ℕ}
  {F : X → V → ℝ} {P : X → Prop} {B : J → X → V → Prop}

variable {Q : X → Prop}

variable {W f : X → ℝ} {A : ℝ}

variable {m : ℕ}

theorem witness (u : ∀ x v, 0 ≤ F x v) (pn : 0 ≤ δ)
    (h : pr σ (fun x => P x ∧ z μ F x < 1-δ) ≤ ε)
    (t : Against σ P (total μ F B) c e) (p : 0 ≤ A)
    (cap : ∀ x, 0 ≤ W x ∧ W x ≤ A) (big : exp (-d)/2 < avg σ W P)
    (slack : δ + c ≤ 1/2) (fee : A*(ε+e) ≤ exp (-d)/8) :
    ∃ x, P x ∧ 1/4 < gain μ F B x := by
  have j := integral u pn h t p cap
  have m := mul_le_mul_of_nonneg_right slack (avg_pos σ (fun x => (cap x).1) P)
  by_contra! n
  have y : joint σ μ W P F B ≤ (1/4)*avg σ W P := by
    rw [joint,avg,avg,mul_sum]
    refine sum_le_sum ?_
    intro x _
    by_cases g : P x
    · rw [if_pos g,if_pos g]
      have b := mul_le_mul_of_nonneg_left (n x g) (mul_nonneg (σ.pos x) (cap x).1)
      linarith only [b]
    simp [g]
  linarith only [j,m,big,fee,y]

omit [Fintype X] [Fintype J] in
theorem substantial {x : X} (h : 1/4 < gain μ F B x) (l : ∀ v, F x v ≤ exp L) :
    exp (-L)/4 < pr μ (safe B x) := by
  have j := h.trans_le (upper (σ := μ) (g := F x) (fun v _ => l v))
  rw [exp_neg,inv_eq_one_div,div_right_comm,div_lt_iff₀ (exp_pos _),mul_comm]
  exact j

#print axioms witness
#print axioms substantial
end Bounds562.Star.Attach
