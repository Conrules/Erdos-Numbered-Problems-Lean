import ErdosGraph3.SplitDeleteMarked
import ErdosGraph3.SplitAttachSingle

/-!
# Reading joint coordinates as leaves and a centre

The centre initially has a product reference law. Tilting only that
law by a nonnegative density gives its normalized distribution. The
leaf projection in this representation can itself be a pair of
independent draws, each of arbitrary length.
-/

noncomputable section
namespace Bounds562.Star.Model
open Finset SimpleGraph Real
open scoped Classical

open Split Delete Attach

variable {I X V Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype V] [Fintype Y]
  {μ ν : Law V} {σ : Law X} {F : X → V → ℝ} {c p q e b η ε L H D R : ℝ}
  {S : I → Law Y} {Z O : Finset I} {W : V → ℝ} {P : X → Prop}

structure Coordinates (S : I → Law Y) (σ : Law X) (ν : Law V) where
  Z : Finset I
  O : Finset I
  leaf : (I → Y) → X
  old : (I → Y) → V
  disjoint : Disjoint Z O
  leaf_dep : ∀ x y, (∀ i ∈ Z, x i = y i) → leaf x = leaf y
  old_dep : ∀ x y, (∀ i ∈ O, x i = y i) → old x = old y
  product : ∀ f : X → V → ℝ,
    integral S (fun x => f (leaf x) (old x)) = mean σ (fun x => mean ν (f x))

structure Tilt (ν μ : Law V) (W : V → ℝ) (q : ℝ) : Prop where
  pos : 0 < q
  density : ∀ v, ν v * W v = q * μ v

variable (C : Coordinates S σ ν)

def test (P : X → Prop) (x : I → Y) := ind (P (C.leaf x))

theorem test_on (P : X → Prop) : On C.Z (test C P) :=
  fun x y h => by rw [test,test,C.leaf_dep x y h]

theorem test_bound (P : X → Prop) : Delete.Bound (test C P) 1 :=
  ⟨zero_le_one,fun _ => ⟨ind_pos _,ind_le _⟩⟩

theorem test_sum (P : X → Prop) : integral S (test C P) = pr σ P := by
  unfold test
  simpa only [mean_const,event] using C.product (fun x _ => ind (P x))

theorem old_sum (W : V → ℝ) : integral S (fun x => W (C.old x)) = mean ν W := by
  simpa only [mean_const] using C.product (fun _ => W)

theorem Tilt.total (t : Tilt ν μ W q) : mean ν W = q := by
  rw [mean]
  simp only [t.density,← mul_sum,μ.total,mul_one]

theorem Tilt.mul (t : Tilt ν μ W q) (f : V → ℝ) :
    mean ν (fun x => W x * f x) = q * mean μ f := by
  rw [mean,mean,mul_sum]
  exact sum_congr rfl fun x _ => by rw [← mul_assoc,t.density,mul_assoc]

theorem Tilt.weighted (t : Tilt ν μ W q) (P : X → Prop) (F : X → V → ℝ) :
    integral S (fun x => test C P x * (W (C.old x) * F (C.leaf x) (C.old x))) =
    q * avg σ (z μ F) P := by
  unfold test
  rw [C.product (fun x v => ind (P x) * (W v * F x v)),mask_avg]
  simp only [Star.left,t.mul,z]
  rw [← Star.left]
  exact mean_eq σ fun _ => mul_left_comm _ _ _

#print axioms test_sum
#print axioms old_sum
#print axioms Tilt.weighted
end Bounds562.Star.Model
