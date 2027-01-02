import ErdosGraph3.SplitAttachFrozen

/-!
# A marked pair survives deletion of all other factors

This verifies the marked estimate at a single future directly from
rectangle tests on individual rows. The forbidden event can be any
predicate dominated by the response mask.
-/

noncomputable section
namespace Bounds562.Star.Attach
open Finset SimpleGraph Real
open scoped Classical

open Split Copies

variable {X V J Y : Type} [Fintype X] [Fintype V] [Fintype J] [Fintype Y]
  {μ : Law V} {σ : Law X} {a b c d e M H R L η ε δ : ℝ} {n k : ℕ}
  {F : X → V → ℝ} {P : X → Prop} {B : J → X → V → Prop}

variable {I : Type} [Fintype I] [DecidableEq I] {S : I → Law X}
  {K G U : (I → X) → V → ℝ} {D : Finset I} {w : ℝ}

variable {F₀ : I → X → V → ℝ} {E : Finset I}

theorem Compare.majorant {f g h : X → ℝ} (t : Compare σ f g c b e)
    (pc : 0 ≤ c) (r : ∀ x, g x ≤ h x) : Compare σ f h c b e := by
  intro Q
  apply (t Q).trans
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ pc) le_rfl) le_rfl
  apply sum_le_sum
  intro x _
  by_cases m : Q x
  · rw [if_pos m,if_pos m]
    exact mul_le_mul_of_nonneg_left (r x) (σ.pos x)
  simp [m]

omit [Fintype X] in
theorem masked (μ : Law V) (F : X → V → ℝ) (D : X → V → Prop) (x : X) :
    z μ (fun y v => F y v * ind (D y v)) x = avg μ (F x) (D x) := by
  rw [mask_avg]
  exact mean_eq μ fun _ => mul_comm _ _

theorem two {i j : I} (ij : i ≠ j)
    (p : 0 ≤ δ) (l : δ ≤ L)
    (u : ∀ x v, 0 ≤ F x v ∧ F x v ≤ exp L)
    (r : ∀ i, Rectangle μ (S i) F (1+δ) (exp (-H)))
    (D : X → X → V → Prop) (A : X → X → V → ℝ)
    (w : ∀ x y v, ind (D x y v) ≤ A x y v)
    (nI : Fintype.card I = n) :
    Compare (productLaw S)
      (fun x => avg μ (kernel (fun _ : I => F) x) (D (x i) (x j)))
      (fun x => Screen.response μ F A (x i) (x j))
      (exp (n*δ)) 0 (n*exp (n*L-H)) := by
  let M₀ (x : I → X) (v : V) := ind (D (x i) (x j) v)
  have k := complement_test (F₀ := fun _ : I => F) (E := {i,j}) p l (fun _ => u) r M₀
    (fun _ _ => ⟨ind_pos _,ind_le _⟩) (by
      intro x y
      funext v
      simp [M₀,Graph.refresh]) nI
  have id : z μ (fun x v => kernel (fun _ : I => F) x v * M₀ x v) =
      fun x => avg μ (kernel (fun _ : I => F) x) (D (x i) (x j)) :=
    funext (masked μ (kernel (fun _ : I => F)) (fun (x : I → X) => D (x i) (x j)))
  rw [id] at k
  refine k.majorant (exp_pos _).le ?_
  intro x
  apply mean_mono
  intro v
  simp only [block,prod_insert (show i ∉ ({j} : Finset I) by simp [ij]),prod_singleton,M₀]
  exact mul_le_mul_of_nonneg_left (w _ _ _) (mul_nonneg (u _ _).1 (u _ _).1)

#print axioms two
end Bounds562.Star.Attach
