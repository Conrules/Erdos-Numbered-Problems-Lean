import ErdosGraph3.BalancedSecondCombine

/-!
# A signed quadratic term for rectangular matrices

The reference width at t rows is x^t. The correction is
quadratic in the normalized width A, vanishes at A = 1 and
can be negative. Its coefficient of A² contracts at each step.
The last term bounds the accumulated errors of smaller order.
-/

noncomputable section
namespace Bounds714.Second
open Finset Filter Bounds1158.Matrix
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d u v w D M A B L : ℝ}

def width (x : ℝ) (t m : ℕ) := (m:ℝ)/x^t

def density (x : ℝ) (r t E : ℕ) := (E:ℝ)/(x^r*x^(t-1))

def potential (t : ℕ) (A : ℝ) := 2/(t:ℝ)*(A^2-1) - 2*(A-1)

def weight (r : ℕ) (A : ℝ) := 1+A^r

def factor (r : ℕ) : ℝ := 2*r

def high (r : ℕ) : ℝ := 1+(2*(r:ℝ))^r + 2^r*(r:ℝ)

def error (r : ℕ) : ℝ := 2*r*(high r+1)

def cost (r : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 4*(r:ℝ)^3
  | t+3 => high r + factor r*error r + cost r (t+2)*high r + 4*(factor r)^2

lemma step_cost (h : 2 ≤ t) (r : ℕ) :
    cost r (t+1) = high r + factor r*error r + cost r t*high r + 4*(factor r)^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm 2 k,cost]

lemma cost_pos (r t : ℕ) : 0 ≤ cost r t := by
  induction t with
  | zero => simp [cost]
  | succ t ih =>
    by_cases h : 2 ≤ t
    · rw [step_cost h]
      unfold error high factor
      positivity
    rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl
    · exact le_rfl
    · change 0 ≤ 4*(r:ℝ)^3
      positivity

lemma weight_one (u : 0 ≤ A) (r : ℕ) : 1 ≤ weight r A := by
  unfold weight
  exact le_add_of_nonneg_right (by positivity)

lemma weight_self (u : 0 ≤ A) (h : 1 ≤ r) : A ≤ weight r A := by
  simpa only [pow_one,weight] using power_le u h

def Estimate (x : ℝ) (r t m E : ℕ) :=
    x*(density x r t E - width x t m) ≤
      half r + factor r*potential t (width x t m) + cost r t*weight r (width x t m)/x

#print axioms step_cost
#print axioms cost_pos
#print axioms weight_one
#print axioms weight_self
end Bounds714.Second
