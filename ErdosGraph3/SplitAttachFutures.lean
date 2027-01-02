import ErdosGraph3.SplitAttachRepeat
import ErdosGraph3.SplitAttachTilt
import ErdosGraph3.SplitRoleMoment

/-!
# A law on a single packet and a full list of fresh positions

We explicitly integrate independent future coordinates under the
same leaf tuple and impose every exclusion at every future. The
cost bound is relative to the full product on leaves and futures.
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

def refLaw (σ : Law X) (μ : Law V) (m : ℕ) :=
  σ.prod (productLaw (fun _ : Fin m => μ))

def massFn (W : X → ℝ) (F : X → V → ℝ) (m : ℕ) (x : X × (Fin m → V)) :=
  W x.1 * ∏ i, F x.1 (x.2 i)

def valid (P : X → Prop) (B : J → X → V → Prop) (m : ℕ) (x : X × (Fin m → V)) :=
  P x.1 ∧ ∀ i, safe B x.1 (x.2 i)

omit [Fintype X] [Fintype J] in
theorem gain_pow (μ : Law V) (F : X → V → ℝ) (B : J → X → V → Prop) (m : ℕ) (x : X) :
    gain μ F B x ^ m =
      ∑ u : Fin m → V, if ∀ i, safe B x (u i)
        then (∏ i, μ (u i)) * ∏ i, F x (u i) else 0 := by
  have h := Role.copy_sum (Fin m) (fun x v => μ v * F x v) (safe B) x
  simp only [Fintype.card_fin,Role.every,Role.copies,prod_mul_distrib] at h
  have hs : (fun a b : Fin m => Classical.propDecidable (a = b)) =
      instDecidableEqFin m := Subsingleton.elim _ _
  rw [hs] at h
  exact h.symm

omit [Fintype J] in
theorem many_eq (σ : Law X) (μ : Law V) (W : X → ℝ) (P : X → Prop)
    (F : X → V → ℝ) (B : J → X → V → Prop) (m : ℕ) :
    many σ μ W P F B m =
      Role.part (refLaw σ μ m) (massFn W F m) (valid P B m) := by
  unfold many avg Role.part Role.event
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  by_cases h : P x
  · simp only [gain_pow,mul_sum,valid,h,true_and,refLaw,Law.prod,productLaw,massFn]
    refine sum_congr rfl ?_
    intro u _
    by_cases v : ∀ i, safe B x (u i) <;> simp [v]
    ring
  simp [h,valid]

def Acquired (σ : Law X) (μ : Law V) (W : X → ℝ) (P : X → Prop)
    (F : X → V → ℝ) (B : J → X → V → Prop) (m : ℕ) (d : ℝ) :=
  ∃ ρ : Law (X × (Fin m → V)), Role.allowed ρ (refLaw σ μ m) (valid P B m) ∧
    (∀ x, 0 < ρ x → 0 < massFn W F m x) ∧
    Role.cost ρ (refLaw σ μ m) (fun x => -log (massFn W F m x)) < d + log 8

omit [Fintype J] in
theorem acquired (u : ∀ x v, 0 ≤ F x v) (w : ∀ x, 0 ≤ W x)
    (big : exp (-d)/8 < many σ μ W P F B m) : Acquired σ μ W P F B m d := by
  rw [many_eq] at big
  have g : ∀ x, 0 ≤ massFn W F m x :=
    fun x => mul_nonneg (w x.1) (prod_nonneg (fun i _ => u x.1 (x.2 i)))
  simpa only [zero_add,Acquired] using
    tilt (u := fun x => -log (massFn W F m x)) (a := 0) g big (by intros; simp)

#print axioms gain_pow
#print axioms many_eq
#print axioms acquired
end Bounds562.Star.Attach
