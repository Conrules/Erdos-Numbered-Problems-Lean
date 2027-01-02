import ErdosGraph3.SplitDeletePair

/-!
# Preservation of a small leaf event in the middle error

Dropping the host edges of a triple leaves a graph. Its integral
against a mask on independent leaves is controlled by the mean of
the mask, up to the sharp error only. Large pair caps do not
multiply that mean.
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

theorem budget_mono {a b c : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (s : k ≤ n) (h : b ≤ c) : budget p k a b ≤ budget p n a c := by
  have p₀ : 0 ≤ p := zero_le_one.trans hp
  unfold budget
  exact mul_le_mul (pow_le_pow_right₀ hp s)
    (add_le_add le_rfl (mul_le_mul (Nat.cast_le.mpr s) h hb (by positivity)))
    (by positivity) (by positivity)

theorem Pairs.middle (t : Pairs S U G L p ε) (s : V ⊆ U) (w : Bound f 1)
    (u : ∀ e ∈ U, Seen e 1 f 1) :
    density S f G V ≤ budget p U.card (integral S f) (exp (U.card*L)*ε) := by
  have h := (t.mono s).remove (empty_subset V) w (fun i hi _ => u i (s hi))
  have id : density S f G ∅ = integral S f := by simp [density,layers]
  rw [id,one_mul] at h
  have hn := card_le_card s
  exact h.trans (budget_mono t.mult (mean_nonneg _ (fun x => (w.2 x).1))
    (mul_nonneg (exp_pos _).le t.sharp) hn
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) t.pos)) t.sharp))

structure Triples (S : I → Law X) (U T : Finset (Finset I))
    (G W : Finset I → (I → X) → ℝ) (L D p η ε : ℝ) : Prop where
  graph : Pairs S U G L p ε
  pos : 0 ≤ D
  middle : 0 ≤ η
  simple : Simple T 3 W D
  test : ∀ e ∈ T, Triple S e (layers G (host U e)) (W e) p η ε

def cost (n k : ℕ) (L D p η ε a : ℝ) :=
  exp (k*D) * η * budget p n a (exp (n*L)*ε) + exp (n*L) * exp (k*D) * ε

theorem Triples.pos_cost (t : Triples S U T G W L D p η ε) (h : Bound f 1) :
    0 ≤ cost U.card T.card L D p η ε (integral S f) := by
  have g : 0 ≤ p := zero_le_one.trans t.graph.mult
  have i := t.graph.sharp
  have j := t.middle
  have z : 0 ≤ integral S f := mean_nonneg _ (fun x => (h.2 x).1)
  unfold cost budget
  positivity

#print axioms Pairs.middle
#print axioms Triples.pos_cost
end Bounds562.Star.Delete
