import ErdosGraph3.SplitDeleteMask

/-!
# Globalizing one-sided upper tests

The middle error charges only the mass of the singleton masks.
This is important when the caps on pair factors are much larger
than the caps on triple factors. The sharp error may pay all caps.
-/

noncomputable section
namespace Bounds562.Star.Delete
open Finset SimpleGraph Real
open scoped Classical

open Split

variable {I X : Type} [DecidableEq I]
  {e a b E : Finset I} {k n : ℕ} {f g h K F : (I → X) → ℝ}
  {A B C p q r H L D δ η ε : ℝ}

variable [Fintype I] [Fintype X] {S : I → Law X}

def integral (S : I → Law X) (f : (I → X) → ℝ) := mean (productLaw S) f

def Pair (S : I → Law X) (e : Finset I) (K : (I → X) → ℝ) (p ε : ℝ) :=
  ∀ f A, Local e 1 f A →
    integral S (fun x => f x * K x) ≤ p * integral S f + A*ε

def Triple (S : I → Law X) (e : Finset I) (K F : (I → X) → ℝ) (p η ε : ℝ) :=
  ∀ f g A B, Local e 1 f A → Local e 2 g B →
    integral S (fun x => f x * g x * K x * F x) ≤
      p * integral S (fun x => f x * g x * K x) + B*η*integral S f + A*B*ε

theorem Pair.lift (t : Pair S e K p ε) (s : On e K) (u : Seen e 1 f A) :
    integral S (fun x => f x * K x) ≤ p * integral S f + A*ε := by
  have h := mean_mono (productLaw S) (fun x => t _ _ (u x))
  unfold integral at *
  rw [mean_add,left,mean_const,Graph.resample S e f] at h
  rw [← Graph.resample S e (fun x => f x * K x)]
  simp only [s.fixed]
  exact h

theorem Triple.lift (t : Triple S e K F p η ε) (s : On e K) (w : On e F)
    (u : Seen e 1 f A) (v : Seen e 2 g B) :
    integral S (fun x => f x * g x * K x * F x) ≤
      p * integral S (fun x => f x * g x * K x) + B*η*integral S f + A*B*ε := by
  have h := mean_mono (productLaw S) (fun x => t _ _ _ _ (u x) (v x))
  unfold integral at *
  rw [mean_add,mean_add,left,left,mean_const,Graph.resample S e f] at h
  rw [← Graph.resample S e (fun x => f x * g x * K x * F x),
    ← Graph.resample S e (fun x => f x * g x * K x)]
  simp only [s.fixed,w.fixed]
  exact h

#print axioms Pair.lift
#print axioms Triple.lift
end Bounds562.Star.Delete
