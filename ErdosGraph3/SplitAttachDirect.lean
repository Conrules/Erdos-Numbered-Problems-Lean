import ErdosGraph3.SplitAttachBatch
import ErdosGraph3.SplitAttachChange

/-!
# Insertion from a single rectangle condition

In the one-role model the list tests, the marked tests and all
future restrictions now follow from one rectangle condition on the
original receiver. There are no outside roles to preserve in this
result. The hypothesis on the mask specifies what counts as a
forbidden triple.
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

def Precise (t : Receiver A σ E) (δ H : ℝ) :=
  Rectangle t.τ t.ρ t.G (1+δ) (exp (-(H+(A.r+2))))

def Packet (t : Receiver A σ E) (D : X → X → X → Prop) (m : ℕ) :=
  ∃ T : Laws X A.k, Fits (A.r+2) t.ρ A.k T ∧ Screen.OnScreen T t.S ∧
    ∃ W : Block X A.k → ℝ, Bundle A.family A.d A.k T W ∧ received t D m T W

theorem RepeatBudget.direct (y : RepeatBudget t δ H b R m)
    (r : Precise t δ H) (w : ∀ x z v, ind (D x z v) ≤ t.B x z v)
    (m₀ : 0 ≤ A.M) (h : Insertion t) : Packet t D m := by
  obtain ⟨T,p,s,W,z,U,q,g⟩ := h
  exact ⟨T,p,s,W,z,y.batch (fun i => change r (p i)) w m₀ z q g⟩

theorem direct {ζ : Law X} (y : RepeatBudget t δ H b R m)
    (r : Precise t δ H) (w : ∀ x z v, ind (D x z v) ≤ t.B x z v)
    (m₀ : 0 ≤ A.M) (v : Dom 1 ζ σ)
    (p : Screen.passes ζ t.screen) (h : ¬ Rare A.family A.colour ζ A.r A.d A.k E) :
    Packet t D m :=
  y.direct r w m₀ (t.insert m₀ v p h)

theorem pass {S : X → Prop} {g : Prop} (parent : SimpleGraph X)
    (y : RepeatBudget t δ H b R m) (r : Precise t δ H)
    (w : ∀ x z v, ind (D x z v) ≤ t.B x z v)
    (m₀ : 0 ≤ A.M) (p : ∀ x, S x → t.screen x) (move : Packet t D m → g) :
    Child A g σ S parent E :=
  Or.inr ⟨t,p,fun h => move (y.direct r w m₀ h)⟩

#print axioms direct
#print axioms pass
end Bounds562.Star.Attach
