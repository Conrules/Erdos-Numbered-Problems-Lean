import ErdosGraph3.SplitAttachSingle
import ErdosGraph3.SplitAttachFutures

/-!
# An insertion with a common packet at every future

All futures share the same red clique. The proof uses only
the receiver's two-row response, upper tests on pairs and explicit
numerical bounds. The present model has no further outside tags.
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

structure RepeatBudget (t : Receiver A σ E) (δ H b R : ℝ) (m : ℕ)
    : Prop extends Budget t δ H b R where
  jointSlack : m * (tol A.k b + Fintype.card (Marks A.k)*(scale A.k δ*(5*t.a))) ≤ 1/2
  jointFee : m * exp (((2:ℝ)^A.k)^2*A.M)*(exp (-R) + Fintype.card (Marks A.k) *
    err A.k t.L H) ≤ exp (-A.d)/8

def received (t : Receiver A σ E) (D : X → X → X → Prop) (m : ℕ)
    (T : Laws X A.k) (W : Block X A.k → ℝ) :=
  Acquired (draw A.k T) t.τ W (insist t) (full A.k (fun _ => t.G))
    (flag A.k D) m A.d

theorem RepeatBudget.batch (y : RepeatBudget t δ H b R m)
    (r : ∀ i, Rectangle t.τ (entry A.k T i) t.G (1+δ) (exp (-H)))
    (w : ∀ x z v, ind (D x z v) ≤ t.B x z v)
    (m₀ : 0 ≤ A.M) (z : Bundle A.family A.d A.k T W)
    (big : exp (-A.d)/2 < avg (draw A.k T) W U)
    (good : ∀ x, U x → insist t x) :
    received t D m T W := by
  let Z := y.toBudget.centre r w
  have cap := z.bounds m₀
  have pn : ∀ x v, 0 ≤ full A.k Z.K x v :=
    fun x v => prod_nonneg (fun i _ => (Z.suite.cap i (entry _ x i) v).1)
  have j := big.trans_le (avg_mono (draw A.k T) (fun x => (cap x).1) good)
  have marks := Z.marks.mark (a := 5*t.a) (U := insist t) Z.cn (fun _ h => h.2)
  have joint : (m:ℝ) * (tol A.k Z.b +
      Fintype.card (Marks A.k) * (Z.c * (5*t.a) + Z.u)) ≤ 1/2 := by
    change (m:ℝ) * (tol A.k b +
      Fintype.card (Marks A.k) * (scale A.k δ * (5*t.a) + 0)) ≤ 1/2
    rw [add_zero]
    exact y.jointSlack
  have zt := Z.pos
  exact acquired pn (fun x => (cap x).1) (repeated pn (by unfold tol; positivity)
    (block_lower Z.suite Z.pos Z.small Z.sharp Z.leaf _) marks (exp_pos _).le cap j
    joint y.jointFee)

#print axioms RepeatBudget.batch
end Bounds562.Star.Attach
