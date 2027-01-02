import ErdosGraph3.SplitAttachNumerical

/-!
# A fixed precision schedule from the packet parameters

One row test at the stated exponent suffices uniformly in the list
of incoming laws. The marked threshold and the tolerance for the
star both scale inversely with m times the square of the number of
leaves.
-/

noncomputable section
namespace Bounds562.Star.Attach
open Finset SimpleGraph Real
open scoped Classical

open Split Copies Trial

variable {X V J : Type} [Fintype X] [Fintype V] [Fintype J]
  {A : Request X} {σ : Law X} {E : SimpleGraph X} {t : Receiver A σ E}
  {T : Laws X A.k} {U : Block X A.k → Prop} {W : Block X A.k → ℝ}
  {a : ℝ}

variable {b L δ H R : ℝ} {D : X → X → X → Prop}

variable {m : ℕ}

variable {k : ℕ} {d M : ℝ}

def allowance (m k : ℕ) : ℝ := 1/(100*m*width k)

def precision (m k : ℕ) : ℝ := allowance m k / (4*((2:ℝ)^k+1))

def depth (m k : ℕ) (M d L : ℝ) : ℝ :=
  let R := sharpCost m k M d
  max R (price (tune (2^k)) (2^k) L (allowance m k) R) + overhead (2^k) L

theorem rates (m₀ : 0 < m) (k : ℕ) :
    0 < allowance m k ∧ allowance m k ≤ 1 ∧
    0 ≤ precision m k ∧ precision m k ≤ 1 ∧
    4*((2:ℝ)^k+1)*precision m k ≤ allowance m k ∧
    100*m*width k*allowance m k ≤ 1 := by
  have i : (1:ℝ) ≤ m := by exact_mod_cast m₀
  have j : 1 ≤ width k := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have q : (1:ℝ) ≤ 100*m*width k :=
    one_le_mul_of_one_le_of_one_le (by linarith) j
  have f : 1 ≤ 4*((2:ℝ)^k+1) := by linarith [show 0 ≤ (2:ℝ)^k by positivity]
  have e : 0 < allowance m k := one_div_pos.mpr (by linarith)
  have u : allowance m k ≤ 1 := div_le_self zero_le_one q
  have r := width_pos k
  refine ⟨e,u,div_nonneg e.le (by linarith), (div_le_self e.le f).trans u,?_,?_⟩
  · rw [precision,mul_div_cancel₀ _ (by positivity)]
  rw [allowance,mul_div_cancel₀ _ (by positivity)]

theorem schedule (m₀ : 0 < m) (l : 1 ≤ t.L) (a : t.a ≤ allowance m A.k) :
    RepeatBudget t (precision m A.k) (depth m A.k A.M A.d t.L)
      (allowance m A.k) (sharpCost m A.k A.M A.d) m := by
  obtain ⟨pb,ub,p,j,h,u⟩ := rates m₀ A.k
  have e : (1:ℝ) ≤ m := by exact_mod_cast m₀
  have da : 0 ≤ t.a := le_trans (by linarith [t.pos]) t.scale
  have v := (mul_le_mul_of_nonneg_left a
    (show 0 ≤ 100*m*width A.k from mul_nonneg (by positivity) (width_pos _).le)).trans u
  have s := slack_bound da p pb ub h u v
  have q := fee_bound (M := A.M) (d := A.d) (H := depth m A.k A.M A.d t.L)
    m₀ (show 0 ≤ t.L by linarith) le_rfl (add_le_add (le_max_left _ _) le_rfl)
  refine ⟨⟨p,j.trans l,pb,ub,h,add_le_add (le_max_right _ _) le_rfl,?_,?_⟩,s,q⟩
  · apply le_trans _ s
    apply le_mul_of_one_le_left _ e
    unfold tol scale
    positivity
  · apply le_trans _ q
    rw [mul_assoc (m:ℝ)]
    apply le_mul_of_one_le_left _ e
    unfold err
    positivity

#print axioms rates
#print axioms schedule
end Bounds562.Star.Attach
