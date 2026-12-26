import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Data.Fintype.Powerset

/-!
# Choosing directions for two fixed-point-free involutions

Pairs given by either involution have opposite orientations.
The orbits of their product are disjoint from their reversals.
This gives a simultaneous orientation without a connectedness
assumption.
-/

noncomputable section
namespace Bounds552.Two
open Equiv Equiv.Perm
open scoped Classical
variable {D : Type} {f g : D → D}

theorem separate (s : Function.Involutive f) (t : Function.Involutive g)
    (sf : ∀ x, f x ≠ x) (tg : ∀ x, g x ≠ x) (p : Perm D) (e : ∀ x, p x = f (g x))
    (n : ℕ) (x : D) : (p^n) x ≠ f x := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => exact (sf x).symm
  | one =>
    rw [pow_one,e]
    exact fun h => tg x (s.injective h)
  | more n h _ =>
    intro bad
    apply h (p x)
    apply p.injective
    rw [show p ((p^n) (p x)) = (p^(n+2)) x by
        rw [pow_succ',pow_succ,mul_apply,mul_apply],bad]
    rw [e x,e (f _),s,t]

theorem directions [Fintype D] (s : Function.Involutive f) (t : Function.Involutive g)
    (sf : ∀ x, f x ≠ x) (tg : ∀ x, g x ≠ x) :
    ∃ b : D → Prop, (∀ x, b (f x) ↔ ¬ b x) ∧ (∀ x, b (g x) ↔ ¬ b x) := by
  let p : Perm D := ⟨fun x => f (g x),fun x => g (f x),
    fun x => by simp only [s _,t _],fun x => by simp only [s _,t _]⟩
  let a (x : D) := Finset.univ.filter (p.SameCycle x)
  have shift (x : D) : a (p x) = a x := by ext; simp [a,sameCycle_apply_left]
  have dis (x : D) : a (f x) ≠ a x := by
    intro eq
    have hx : f x ∈ a x := by
      rw [← eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,SameCycle.rfl⟩
    obtain ⟨n,_,_,bad⟩ := SameCycle.exists_pow_eq p (Finset.mem_filter.mp hx).2
    exact separate s t sf tg p (fun _ => rfl) n x bad
  let i := Fintype.equivFin (Finset D)
  let b : D → Prop := fun x => i (a x) < i (a (f x))
  have flip (x : D) : b (f x) ↔ ¬ b x := by
    unfold b
    rw [s x,not_lt]
    exact ⟨le_of_lt,fun h => h.lt_of_ne (i.injective.ne (dis x))⟩
  refine ⟨b,flip,?_⟩
  intro x
  have u : a (g x) = a (f x) := by
    rw [← shift (g x),show p (g x) = f (g (g x)) from rfl,t x]
  have v : b (g x) ↔ b (f x) := by
    unfold b
    rw [s x,u,show f (g x) = p x from rfl,shift]
  exact v.trans (flip x)

#print axioms directions
end Bounds552.Two
