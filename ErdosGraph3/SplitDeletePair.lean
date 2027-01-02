import ErdosGraph3.SplitDeleteProduct
import ErdosGraph3.SplitDeleteIteration

/-!
# Deleting a subfamily of weighted pairs

Delete all but a specified subfamily. A fixed mask need only meet
the erased edges properly. In particular an arbitrary function of a
set of leaves is permitted when that set contains no pair factor.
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

structure Pairs (S : I → Law X) (U : Finset (Finset I))
    (G : Finset I → (I → X) → ℝ) (L p ε : ℝ) : Prop where
  pos : 0 ≤ L
  mult : 1 ≤ p
  sharp : 0 ≤ ε
  simple : Simple U 2 G L
  test : ∀ e ∈ U, Pair S e (G e) p ε

theorem Pairs.mono (t : Pairs S U G L p ε) (h : V ⊆ U) : Pairs S V G L p ε :=
  ⟨t.pos,t.mult,t.sharp,t.simple.mono h,fun e he => t.test e (h he)⟩

def density (S : I → Law X) (f : (I → X) → ℝ)
    (G : Finset I → (I → X) → ℝ) (U : Finset (Finset I)) :=
  integral S (fun x => f x * layers G U x)

theorem Pairs.step (t : Pairs S U G L p ε) (s : V ⊆ U) (i : e ∈ V)
    (u : Seen e 1 f A) (b : 0 ≤ A) :
    density S f G V ≤ p * density S f G (V.erase e) + A * exp (U.card * L) * ε := by
  have x := t.simple e (s i)
  have y := t.simple.mono ((erase_subset e V).trans s)
  have z := another (k := 1) y x.1 (notMem_erase e V)
  have g := (t.test e (s i)).lift x.2.1 (u.mul z)
  have r (v : I → X) : f v * layers G (V.erase e) v * G e v = f v * layers G V v := by
    rw [mul_assoc,layers,layers,prod_erase_mul _ _ i]
  simp only [r] at g
  have j : ((V.erase e).card:ℝ)*L ≤ U.card*L :=
    mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card ((erase_subset _ _).trans s))) t.pos
  exact g.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr j) b) t.sharp))

theorem Pairs.remove (t : Pairs S U G L p ε) (s : R ⊆ U) (w : Bound f A)
    (u : ∀ e ∈ U, e ∉ R → Seen e 1 f A) :
    density S f G U ≤ budget p U.card (density S f G R) (A * exp (U.card * L) * ε) := by
  apply iterate t.mult (mul_nonneg (mul_nonneg w.1 (exp_pos _).le) t.sharp) _ s
  · exact fun _ _ b e i j => t.step b i (u e (b i) j) w.1
  exact mean_nonneg _ (fun x => mul_nonneg (w.2 x).1 ((t.simple.mono s).nonneg x))

#print axioms Pairs.step
#print axioms Pairs.remove
end Bounds562.Star.Delete
