import ErdosGraph3.RamseyEquivalentAll
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Finite laws for a conditional reduction of Erdős 562 and 564

We study the proposed upper bound in R. Alweiss, Hexagon
2612.02598v2, Section 1. These files isolate the implications
of the splitting hypothesis. They do not assume that its proof
in that preprint is correct. Logarithmic density bounds here
are pointwise, so they include the support condition.
-/

noncomputable section
namespace Bounds562.Split
open Finset Bounds86 Real
open scoped Classical

structure Law (V : Type) [Fintype V] where
  prob : V → ℝ
  pos : ∀ x, 0 ≤ prob x
  total : ∑ x, prob x = 1

instance {V : Type} [Fintype V] : CoeFun (Law V) (fun _ => V → ℝ) := ⟨Law.prob⟩

variable {V U : Type} [Fintype V] [Fintype U] {σ μ ν : Law V} {ρ : Law U}
  {a b d h r R L : ℝ} {p i n q t : ℕ}

def Law.prod (σ : Law V) (ρ : Law U) : Law (V × U) where
  prob x := σ x.1 * ρ x.2
  pos x := mul_nonneg (σ.pos _) (ρ.pos _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [←Finset.mul_sum,ρ.total,mul_one,σ.total]

def Law.uniform (h : 0 < n) : Law (Fin n) where
  prob _ := (n:ℝ)⁻¹
  pos _ := by positivity
  total := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)

def Dom (R : ℝ) (ν μ : Law V) : Prop := ∀ x, ν x ≤ exp R * μ x

lemma Dom.refl (σ : Law V) (h : 0 ≤ R) : Dom R σ σ := by
  intro x
  exact le_mul_of_one_le_left (σ.pos _) (one_le_exp h)

lemma Dom.mono (u : Dom r ν μ) (l : r ≤ R) : Dom R ν μ :=
  fun x => (u x).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr l) (μ.pos x))

lemma Dom.comp (u : Dom r ν μ) (v : Dom a μ σ) (l : r+a ≤ R) : Dom R ν σ := by
  refine Dom.mono (R := R) ?_ l
  intro x
  rw [exp_add,mul_assoc]
  exact (u x).trans (mul_le_mul_of_nonneg_left (v x) (exp_pos _).le)

def avg (σ : Law V) (w : V → ℝ) (P : V → Prop) :=
  ∑ x, if P x then σ x * w x else 0

def pr (σ : Law V) (P : V → Prop) := avg σ (fun _ => 1) P

lemma avg_pos (σ : Law V) {w : V → ℝ} (u : ∀ x, 0 ≤ w x) (P : V → Prop) :
    0 ≤ avg σ w P := by
  apply sum_nonneg
  intro x _
  split
  · exact mul_nonneg (σ.pos x) (u x)
  exact le_rfl

lemma avg_mono (σ : Law V) {w : V → ℝ} (u : ∀ x, 0 ≤ w x) {P Q : V → Prop}
    (h : ∀ x, P x → Q x) : avg σ w P ≤ avg σ w Q := by
  apply sum_le_sum
  intro x _
  by_cases e : P x
  · simp only [if_pos e,if_pos (h x e),le_refl]
  rw [if_neg e]
  split
  · exact mul_nonneg (σ.pos _) (u _)
  exact le_rfl

lemma avg_never (σ : Law V) (w : V → ℝ) {P : V → Prop} (h : ∀ x, ¬P x) :
    avg σ w P = 0 := by simp [avg,h]

#print axioms Dom.comp
#print axioms avg_pos
#print axioms avg_mono
end Bounds562.Split
