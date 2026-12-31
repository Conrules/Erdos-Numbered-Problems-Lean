import ErdosGraph3.BicliqueCodePacking

/-!
# Counting ones in a row

Encode entries by zero and one for counting and by
signed units for the polynomial bound.
-/

noncomputable section
namespace Bounds560.Rows
open Finset Real Bounds560.Code
open scoped Classical

variable {V W : Type} {X H : Finset V} {Y : Finset W} {A : V → W → Prop}
  {x y : V} {i j : W} {a b c d t u r p q z : ℝ} {m n k : ℕ}

def entry (A : V → W → Prop) (x : V) (i : W) : ℝ := if A x i then 1 else 0

def sign (A : V → W → Prop) (x : V) (i : W) : ℝ := 2 * entry A x i - 1

def count (A : V → W → Prop) (Y : Finset W) (x : V) :=
  ∑ i ∈ Y, entry A x i

def common (A : V → W → Prop) (Y : Finset W) (x y : V) :=
  dot Y (entry A) x y

def edges (A : V → W → Prop) (X : Finset V) (Y : Finset W) :=
  ∑ x ∈ X, count A Y x

def cap (A : V → W → Prop) (X : Finset V) (Y : Finset W) (t : ℝ) :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → common A Y x y ≤ t

lemma binary (A : V → W → Prop) : Signs (sign A) := by
  intro x i
  unfold sign entry
  split <;> norm_num

lemma count_eq (A : V → W → Prop) (Y : Finset W) (x : V) :
    count A Y x = #({i ∈ Y | A x i}) := by
  simp only [count,entry,←sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma common_eq (A : V → W → Prop) (Y : Finset W) (x y : V) :
    common A Y x y = #({i ∈ Y | A x i ∧ A y i}) := by
  have e (i : W) : entry A x i * entry A y i = if A x i ∧ A y i then (1:ℝ) else 0 := by
    by_cases h : A x i <;> simp [entry,h]
  simp only [common,dot,e,←sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma sign_dot (A : V → W → Prop) (Y : Finset W) (x y : V) :
    dot Y (sign A) x y = (#Y:ℝ) + 4*common A Y x y - 2*count A Y x - 2*count A Y y := by
  have e (i : W) : sign A x i * sign A y i =
      1 + 4*(entry A x i * entry A y i) - 2*entry A x i - 2*entry A y i := by
    unfold sign
    ring
  simp only [dot,e,common,count,sum_add_distrib,sum_sub_distrib,sum_const,←mul_sum,
    nsmul_eq_mul,mul_one]
#print axioms binary
#print axioms count_eq
#print axioms common_eq
#print axioms sign_dot
end Bounds560.Rows
