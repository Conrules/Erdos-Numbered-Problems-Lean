import ErdosGraph3.SplitDeleteCombine

/-!
# An upper estimate with separate middle and sharp errors

The middle coefficient contains no graph cap. It multiplies the
mass of the primary mask. The graph cap enters only the sharp error.
The two counts are the numbers of graph and triple factors, including
the retained ones.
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

def middle (n k : ℕ) (D p η : ℝ) := p^(n+k) * k * exp (k*D) * η

def sharp (n k : ℕ) (L D p η ε : ℝ) :=
  p^(n+k) * exp (n*L+k*D) * (n+k+k*n*η) * ε

theorem losses (hp : 1 ≤ p) (hD : 0 ≤ D) (hε : 0 ≤ ε) (n k i : ℕ)
    (j : i ≤ k) (L η a b : ℝ) :
    budget p k (budget p n a (exp (i*D)*exp (n*L)*ε))
      (cost n k L D p η ε b) ≤
      p^(n+k)*a + middle n k D p η*b + sharp n k L D p η ε := by
  have p₀ := zero_le_one.trans hp
  have u := exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr j : (i:ℝ) ≤ k) hD)
  have l := mul_le_mul_of_nonneg_left u
    (show 0 ≤ p^(n+k)*n*exp (n*L)*ε by positivity)
  have v := mul_le_mul_of_nonneg_right (one_le_pow₀ hp (n := n))
    (show 0 ≤ p^k*k*exp (n*L)*exp (k*D)*ε by positivity)
  unfold cost budget middle sharp
  rw [exp_add]
  rw [pow_add] at l ⊢
  linarith only [l,v]

theorem Triples.upper (t : Triples S U T G W L D p η ε)
    (w : Bound f 1) (h : Bound g 1) (u : ∀ e ∈ U, Seen e 1 f 1)
    (s : R ⊆ T) (v : ∀ e ∈ T, e ∉ R → Seen e 1 f 1 ∧ Seen e 2 g 1)
    (k : V ⊆ U) (j : ∀ e ∈ U, e ∉ V → Seen e 1 g 1 ∧ ∀ b ∈ R, ¬e ⊆ b) :
    count S f g G W U T ≤
      p^(U.card+T.card)*count S f g G W V R +
      Delete.middle U.card T.card D p η*integral S f + sharp U.card T.card L D p η ε :=
  (t.combined w h u s v k j).trans
    (losses t.graph.mult t.pos t.graph.sharp _ _ _ (card_le_card s) _ _ _ _)

#print axioms losses
#print axioms Triples.upper
end Bounds562.Star.Delete
