import ErdosGraph3.SplitDeleteResponse

/-!
# A masked estimate with an arbitrary pair of fresh leaves

This is the upper deletion estimate (2.16) of Alweiss, Hexagon
2612.02598v2, with explicit coefficients. The middle error scales as
the probability of the entire leaf test. The marked obstruction is
allowed to be any function with values in the unit interval.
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

theorem Triples.marked (t : Triples S U T G W L D p η ε) (z : Leaves Z U T)
    (u : i ∈ Z) (v : j ∈ Z) (d : i ≠ j) (y : o ∉ Z)
    (a : {o,i} ∈ U) (b : {o,j} ∈ U)
    (r : ∀ x, G {o,i} x = J (x i) (x o))
    (s : ∀ x, G {o,j} x = J (x j) (x o))
    (h : On Z f) (w : Bound f 1) (c : ∀ i j o, 0 ≤ Y i j o ∧ Y i j o ≤ 1) :
    count S f (markFn Y o i j) G W U T ≤
      p^(U.card+T.card)*integral S (fun x => f x * link S o i j J Y x) +
      Delete.middle U.card T.card D p η * integral S f + sharp U.card T.card L D p η ε := by
  have q : On {o,i,j} (markFn Y o i j) := by
    intro x x' k
    rw [markFn,markFn,k i (by simp),k j (by simp),k o (by simp)]
  have l := t.mark z h w q ⟨zero_le_one,fun _ => c _ _ _⟩
    (forbid t.simple z u v d o)
  rw [integrate_mark S h u v y J Y (arm_value t.graph.simple z u v d y a b r s)] at l
  exact l

theorem Triples.drop_mask (t : Triples S U T G W L D p η ε) (w : Bound f 1)
    (g : (I → X) → ℝ) (h : ∀ x, g x ≤ K x) :
    count S f g G W U T ≤ count S f K G W U T := by
  apply mean_mono
  intro x
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h x) (w.2 x).1) (t.simple.nonneg x))
    (t.graph.simple.nonneg x)

#print axioms Triples.marked
#print axioms Triples.drop_mask
end Bounds562.Star.Delete
