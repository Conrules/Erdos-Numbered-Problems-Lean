import ErdosGraph3.SplitDeleteArms
import ErdosGraph3.SplitScreenResponse

/-!
# Recovering the exact response from the marked scope

After deleting the other factors, integration in the marked old
coordinate gives the response used by the receiving screen. No
dependency between the independent leaves is introduced.
-/

noncomputable section
namespace Bounds562.Star.Delete
open Finset SimpleGraph Real
open scoped Classical

open Split

variable {I X : Type} [DecidableEq I]
  {e a b E : Finset I} {k n : ℕ} {f g h K F : (I → X) → ℝ}
  {A B C p q r H L D δ η ε : ℝ}

variable {U V R T : Finset (Finset I)} {G W : Finset I → (I → X) → ℝ}

variable [Fintype I] [Fintype X] {S : I → Law X}

variable {O Z : Finset I}

variable {i j o : I} {Y : X → X → X → ℝ} {J : X → X → ℝ}

def markFn (Y : X → X → X → ℝ) (o i j : I) (x : I → X) :=
  Y (x i) (x j) (x o)

def link (S : I → Law X) (o i j : I) (J : X → X → ℝ) (Y : X → X → X → ℝ)
    (x : I → X) := Screen.response (S o) J Y (x i) (x j)

omit [Fintype I] [Fintype X] in
theorem arm_value (t : Simple U 2 G L) (z : Leaves Z U T)
    (u : i ∈ Z) (v : j ∈ Z) (d : i ≠ j) (y : o ∉ Z)
    (a : {o,i} ∈ U) (b : {o,j} ∈ U)
    (r : ∀ x, G {o,i} x = J (x i) (x o))
    (s : ∀ x, G {o,j} x = J (x j) (x o)) (x : I → X) :
    layers G (host U {o,i,j}) x = J (x i) (x o) * J (x j) (x o) := by
  have n : ({o,i} : Finset I) ≠ {o,j} := by
    intro e
    have m : i ∈ ({o,j} : Finset I) := e ▸ (show i ∈ ({o,i} : Finset I) by simp)
    exact d (mem_singleton.mp ((mem_insert.mp m).resolve_left (fun k => y (k ▸ u))))
  rw [layers,both_arms t z u v a b,prod_insert (by simpa only [mem_singleton] using n),prod_singleton,r,s]

theorem integrate_mark (S : I → Law X) (h : On Z f) (u : i ∈ Z) (v : j ∈ Z)
    (y : o ∉ Z) (J : X → X → ℝ) (Y : X → X → X → ℝ)
    (a : ∀ x, layers G (host U {o,i,j}) x = J (x i) (x o) * J (x j) (x o)) :
    density S (fun x => f x * markFn Y o i j x) G (host U {o,i,j}) =
      integral S (fun x => f x * link S o i j J Y x) := by
  have e : i ≠ o := fun k => y (k ▸ u)
  have l : j ≠ o := fun k => y (k ▸ v)
  rw [density,integral,Graph.single S o]
  apply mean_eq
  intro x
  have b (w : X) : f (Function.update x o w) = f x :=
    h _ _ (fun k hk => Function.update_of_ne (show k ≠ o from fun b => y (b ▸ hk)) _ _)
  unfold link Screen.response
  rw [← Star.left]
  apply mean_eq
  intro w
  simp only [markFn,a,b,Function.update_self,Function.update_of_ne e,Function.update_of_ne l]
  ring

#print axioms arm_value
#print axioms integrate_mark
end Bounds562.Star.Delete
