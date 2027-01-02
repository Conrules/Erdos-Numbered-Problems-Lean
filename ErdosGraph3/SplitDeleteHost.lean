import ErdosGraph3.SplitDeleteMiddle

/-!
# Exposing the three host pairs of a triple

Split the neighbouring graph into internal host edges and all other
edges. Reassemble the integrand after applying the triple test and
estimate both additive errors uniformly in the remaining product.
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

def mix (f g : (I → X) → ℝ) (W : Finset I → (I → X) → ℝ)
    (T : Finset (Finset I)) (x : I → X) := f x * g x * layers W T x

def count (S : I → Law X) (f g : (I → X) → ℝ)
    (G W : Finset I → (I → X) → ℝ) (U T : Finset (Finset I)) :=
  density S (mix f g W T) G U

omit [Fintype I] [Fintype X] in
theorem assemble (U V : Finset (Finset I)) (e : Finset I) (x : I → X)
    (f g : (I → X) → ℝ) (G W : Finset I → (I → X) → ℝ) :
    f x * layers G (U \ host U e) x * (g x * layers W V x) * layers G (host U e) x =
      mix f g W V x * layers G U x := by
  have h : host U e ⊆ U := filter_subset _ _
  have j : layers G (U \ host U e) x * layers G (host U e) x = layers G U x :=
    prod_sdiff h
  rw [← j,mix]
  ring

omit [Fintype I] [Fintype X] in
theorem put_back (v : e ∈ V) (x : I → X)
    (f g : (I → X) → ℝ) (G W : Finset I → (I → X) → ℝ) (U : Finset (Finset I)) :
    mix f g W (V.erase e) x * layers G U x * W e x =
      mix f g W V x * layers G U x := by
  have a : layers W (V.erase e) x * W e x = layers W V x :=
    prod_erase_mul _ _ v
  rw [mix,mix,← a]
  ring

theorem Triples.control (t : Triples S U T G W L D p η ε)
    (w : Bound f 1) (u : ∀ e ∈ U, Seen e 1 f 1)
    (r : R ⊆ U) (s : V ⊆ T) :
    exp (V.card * D) * η * density S f G R +
      exp (R.card*L) * exp (V.card*D) * ε ≤ cost U.card T.card L D p η ε (integral S f) := by
  have y : 0 ≤ density S f G R :=
    mean_nonneg _ (fun x => mul_nonneg (w.2 x).1 ((t.graph.simple.mono r).nonneg x))
  have v := t.graph.middle r w u
  have q := exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card s) : (V.card:ℝ) ≤ T.card) t.pos)
  have i := exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card r) : (R.card:ℝ) ≤ U.card) t.graph.pos)
  exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right q t.middle) v y
    (mul_nonneg (exp_pos _).le t.middle)) (mul_le_mul_of_nonneg_right
    (mul_le_mul i q (exp_pos _).le (exp_pos _).le) t.graph.sharp)

#print axioms assemble
#print axioms put_back
#print axioms Triples.control
end Bounds562.Star.Delete
