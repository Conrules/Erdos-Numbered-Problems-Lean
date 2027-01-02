import ErdosGraph3.SplitAttachMasks

/-!
# A lower tail estimate after simultaneous exclusions

If the total marked integral has an upper test on the target and
the unconstrained product has a small lower tail, a single test of
the aggregate marked mass controls failure of the joint conclusion.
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

def poor (μ : Law V) (F : X → V → ℝ) (B : J → X → V → Prop) (P : X → Prop)
    (a : ℝ) (x : X) := P x ∧ gain μ F B x < a

theorem attach (u : ∀ x v, 0 ≤ F x v)
    (h : pr σ (fun x => P x ∧ z μ F x < 1-δ) ≤ ε)
    (t : Against σ P (total μ F B) c e) (p : 0 < η)
    (s : a + c + η + δ ≤ 1) :
    pr σ (poor μ F B P a) ≤ ε + e/η := by
  apply le_trans _ (add_le_add h (t.tail p))
  apply Star.union
  rintro x ⟨hx,j⟩
  by_cases l : z μ F x < 1-δ
  · exact Or.inl ⟨hx,l⟩
  exact Or.inr ⟨hx,by linarith only [s,j,l,remaining u B μ x]⟩

theorem attach_each (u : ∀ x v, 0 ≤ F x v)
    (h : pr σ (fun x => P x ∧ z μ F x < 1-δ) ≤ ε)
    (t : ∀ j, Against σ P (loss μ F B j) c e) (p : 0 < η)
    (s : a + Fintype.card J * c + η + δ ≤ 1) :
    pr σ (poor μ F B P a) ≤ ε + Fintype.card J * e/η :=
  attach u h (combine t) p s

variable {I : Type} [Fintype I] [DecidableEq I] {S : I → Law X}
  {K : I → X → V → ℝ} {U : (I → X) → Prop} {D : J → (I → X) → V → Prop}

theorem list_lower (t : Suite μ S K n L b H) (p : 0 < b) (v : b ≤ 1) (h : 0 < n)
    (w : price (tune n) n L b R ≤ H)
    (g : ∀ y, U y → large μ K b y) :
    pr (productLaw S) (fun y => U y ∧ z μ (kernel K) y < 1-12*(n:ℝ)^2*b) ≤ exp (-R) := by
  apply le_trans _ (t.quadratic_bound p v h w)
  apply avg_mono _ (fun _ => zero_le_one)
  rintro y ⟨hy,j⟩
  exact Or.inr ⟨g y hy,lt_of_lt_of_le (by linarith only [j])
    (neg_le_abs (z μ (kernel K) y - 1))⟩

theorem lists (t : Suite μ S K n L b H) (p : 0 < b) (v : b ≤ 1) (h : 0 < n)
    (w : price (tune n) n L b R ≤ H)
    (g : ∀ y, U y → large μ K b y)
    (marks : Against (productLaw S) U (total μ (kernel K) D) c e) (pi : 0 < η)
    (s : a + c + η + 12*(n:ℝ)^2*b ≤ 1) :
    pr (productLaw S) (poor μ (kernel K) D U a) ≤ exp (-R) + e/η :=
  attach (fun y z => prod_nonneg (fun i _ => (t.cap i (y i) z).1))
    (list_lower t p v h w g) marks pi s

#print axioms attach
#print axioms attach_each
#print axioms lists
end Bounds562.Star.Attach
