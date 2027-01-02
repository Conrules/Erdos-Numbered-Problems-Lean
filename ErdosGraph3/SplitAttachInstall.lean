import ErdosGraph3.SplitAttachCentre

/-!
# Installing a clique and all its joint restrictions

The new law is absolutely continuous with respect to the prescribed
product. Under it the old clique is present, the forbidden events are
absent and the two-row response bounds are retained. Its relative
entropy minus the expected log factor is at most d + log 8.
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

def insist (t : Receiver A σ E) (x : Block X A.k) :=
  clique A.colour E A.k x ∧ Screen.low t.τ t.G t.B (5*t.a) A.k x

def Installed (Z : Centre V J t T) (W : Block X A.k → ℝ)
    (ρ : Law (Block X A.k × V)) :=
  Role.allowed ρ Z.base (Z.good (insist t)) ∧
  (∀ x, 0 < ρ x → 0 < Z.factor W x) ∧
  Role.cost ρ Z.base (fun x => -log (Z.factor W x)) < A.d + log 8

theorem Centre.install (Z : Centre V J t T) (m : 0 ≤ A.M)
    (z : Bundle A.family A.d A.k T W) (big : exp (-A.d)/2 < avg (draw A.k T) W U)
    (r : ∀ x, U x → insist t x) :
    ∃ ρ, Installed Z W ρ := by
  obtain ⟨ρ,h,p,w⟩ := tilt (u := fun x => -log (Z.factor W x)) (a := 0)
    (Z.factor_nn m z) (Z.retained m z big (fun x hx => (r x hx).2))
    (fun x _ _ _ => by simp)
  refine ⟨ρ,?_,p,by simpa using w⟩
  intro x hx
  obtain ⟨n,j,k⟩ := h x hx
  exact ⟨n,r x.1 j,k⟩

theorem Installed.adjust {Z : Centre V J t T} {ρ : Law (Block X A.k × V)}
    (h : Installed Z W ρ) {u : Block X A.k × V → ℝ}
    (g : ∀ x, Z.good (insist t) x → 0 < Z.factor W x → 0 < Z.base x →
      log (Z.factor W x) + u x ≤ a) :
    Role.cost ρ Z.base u < a + A.d + log 8 := by
  have j : ∑ x, ρ x * u x ≤
      (∑ x, ρ x * (-log (Z.factor W x))) + a := by
    conv_rhs => arg 2; rw [← mean_const ρ a]
    rw [mean,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    rcases (ρ.pos x).eq_or_lt with e|e
    · simp [← e]
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ e.le
    linarith only [g x (h.1 x e).2 (h.2.1 x e) (h.1 x e).1]
  have u := h.2.2
  unfold Role.cost at *
  linarith only [u,j]

#print axioms Centre.install
#print axioms Installed.adjust
end Bounds562.Star.Attach
