import ErdosGraph3.StarCopiesExtension
import ErdosGraph3.SplitTrialAlternatives

/-!
# Forbidding several events on a common centre

In the setting of Lemma 2.3 of Alweiss, Hexagon 2612.02598v2,
a marked event need only pass tests supported on the target leaf
tuples. Summing the losses before testing allows an aggregate test
with a single sharp error.
-/

noncomputable section
namespace Bounds562.Star.Attach
open Finset SimpleGraph Real
open scoped Classical

open Split Copies

variable {X V J Y : Type} [Fintype X] [Fintype V] [Fintype J] [Fintype Y]
  {μ : Law V} {σ : Law X} {a b c d e M H R L η ε δ : ℝ} {n k : ℕ}
  {F : X → V → ℝ} {P : X → Prop} {B : J → X → V → Prop}

def safe (B : J → X → V → Prop) (x : X) (v : V) := ∀ j, ¬ B j x v

def gain (μ : Law V) (F : X → V → ℝ) (B : J → X → V → Prop) (x : X) :=
  avg μ (F x) (safe B x)

def loss (μ : Law V) (F : X → V → ℝ) (B : J → X → V → Prop) (j : J) (x : X) :=
  avg μ (F x) (B j x)

def total (μ : Law V) (F : X → V → ℝ) (B : J → X → V → Prop) (x : X) :=
  ∑ j, loss μ F B j x

omit [Fintype X] in
theorem remaining (u : ∀ x v, 0 ≤ F x v) (B : J → X → V → Prop) (μ : Law V) (x : X) :
    z μ F x ≤ gain μ F B x + total μ F B x := by
  unfold z mean gain total loss avg
  rw [sum_comm (s := (univ : Finset J)),← sum_add_distrib]
  refine sum_le_sum ?_
  intro v _
  have n := mul_nonneg (μ.pos v) (u x v)
  have p (j : J) (_ : j ∈ (univ : Finset J)) :
      0 ≤ if B j x v then μ v * F x v else 0 := by split <;> first | exact n | exact le_rfl
  by_cases h : safe B x v
  · rw [if_pos h]
    exact le_add_of_nonneg_right (sum_nonneg p)
  rw [if_neg h,zero_add]
  obtain ⟨j,hj⟩ := not_forall.mp h
  exact (if_pos (not_not.mp hj)).symm.trans_le (single_le_sum p (mem_univ j))

def Against (σ : Law X) (P : X → Prop) (f : X → ℝ) (c e : ℝ) :=
  ∀ Q : X → Prop, (∀ x, Q x → P x) → avg σ f Q ≤ c * pr σ Q + e

theorem combine (t : ∀ j, Against σ P (loss μ F B j) c e) :
    Against σ P (total μ F B) (Fintype.card J * c) (Fintype.card J * e) := by
  intro Q h
  have id : avg σ (total μ F B) Q = ∑ j, avg σ (loss μ F B j) Q := by
    unfold avg total
    rw [sum_comm (s := (univ : Finset J))]
    apply sum_congr rfl
    intro x _
    by_cases g : Q x <;> simp [g,mul_sum]
  rw [id]
  refine (sum_le_sum (fun j _ => t j Q h)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,mul_add,← mul_assoc]

theorem Against.tail {f : X → ℝ} (t : Against σ P f c e) (p : 0 < η) :
    pr σ (fun x => P x ∧ c + η < f x) ≤ e/η := by
  let Q (x : X) := P x ∧ c + η < f x
  have j := t Q (fun _ h => h.1)
  have g : (c+η)*pr σ Q ≤ avg σ f Q := by
    rw [pr,avg,avg,mul_sum]
    apply sum_le_sum
    intro x _
    by_cases h : Q x
    · rw [if_pos h,if_pos h,mul_one,mul_comm]
      exact mul_le_mul_of_nonneg_left h.2.le (σ.pos x)
    rw [if_neg h,if_neg h,mul_zero]
  rw [le_div_iff₀ p]
  change pr σ Q * η ≤ e
  linarith only [g,j]

#print axioms remaining
#print axioms combine
#print axioms Against.tail
end Bounds562.Star.Attach
