import ErdosGraph3.SplitModelProduct

/-!
# Marked regions inside a product expansion

Marking specifies two leaf indices and one outside coordinate. A
mark can overestimate a forbidden event. The reference response is
the exact two-pair integral, evaluated on the two designated leaves.
-/

noncomputable section
namespace Bounds562.Star.Model
open Finset SimpleGraph Real
open scoped Classical

open Split Delete Attach

variable {I X V Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype V] [Fintype Y]
  {μ ν : Law V} {σ : Law X} {F : X → V → ℝ} {c p q e b η ε L H D R : ℝ}
  {S : I → Law Y} {Z O : Finset I} {W : V → ℝ} {P : X → Prop}

variable (M : Expansion I Y σ μ F)

variable {B : X → V → Prop} {g : X → ℝ}

structure Mark (M : Expansion I Y σ μ F) (B : X → V → Prop) (g : X → ℝ) where
  i : I
  j : I
  o : I
  J : Y → Y → ℝ
  A : Y → Y → Y → ℝ
  left : i ∈ M.C.Z
  right : j ∈ M.C.Z
  diff : i ≠ j
  fresh : o ∉ M.C.Z
  one : {o,i} ∈ M.U
  two : {o,j} ∈ M.U
  eqOne : ∀ x, M.G {o,i} x = J (x i) (x o)
  eqTwo : ∀ x, M.G {o,j} x = J (x j) (x o)
  range : ∀ i j o, 0 ≤ A i j o ∧ A i j o ≤ 1
  covers : ∀ x, ind (B (M.C.leaf x) (M.C.old x)) ≤ markFn A o i j x
  ref : ∀ x, link M.S o i j J A x = g (M.C.leaf x)

theorem leaf_avg (C : Coordinates S σ ν) (g : X → ℝ) (P : X → Prop) :
    integral S (fun x => test C P x * g (C.leaf x)) = avg σ g P := by
  unfold test
  rw [C.product (fun x _ => ind (P x)*g x),mask_avg]
  simp only [mean_const]

variable {M} (a : Mark M B g)
include a

theorem marked_mass (P : X → Prop) :
    M.q * avg σ (fun x => avg μ (F x) (B x)) P ≤
      Delete.count M.S (test M.C P) (markFn a.A a.o a.i a.j) M.G M.K M.U M.T := by
  have j (x : X) : avg μ (F x) (B x) =
      z μ (fun x v => F x v * ind (B x v)) x := (masked _ _ _ x).symm
  simp_rw [j]
  rw [← Tilt.weighted M.C M.tilt]
  apply mean_mono
  intro x
  have m := mul_le_mul_of_nonneg_right (M.full x)
    (ind_pos (B (M.C.leaf x) (M.C.old x)))
  have v := mul_le_mul_of_nonneg_right (a.covers x)
    (mul_nonneg (M.tests.simple.nonneg x) (M.tests.graph.simple.nonneg x))
  have w := mul_le_of_le_one_left (mul_nonneg (M.tests.simple.nonneg x)
    (M.tests.graph.simple.nonneg x)) (M.mask.2 x).2
  have u := mul_le_mul_of_nonneg_right w (ind_pos (B (M.C.leaf x) (M.C.old x)))
  have l := mul_le_mul_of_nonneg_left (show
    M.W (M.C.old x) * F (M.C.leaf x) (M.C.old x) * ind (B (M.C.leaf x) (M.C.old x)) ≤
    markFn a.A a.o a.i a.j x * (layers M.K M.T x * layers M.G M.U x) by
      linarith only [m,v,u]) (show 0 ≤ test M.C P x from ind_pos _)
  unfold mix
  linarith only [l]

#print axioms leaf_avg
#print axioms marked_mass
end Bounds562.Star.Model
