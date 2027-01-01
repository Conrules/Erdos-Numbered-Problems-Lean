import ErdosGraph3.StarCopiesRectangles

/-!
# Removing the ceiling from the sharp exponent

At q=1, H = (6m+4)(2nL+1-log b)+m already suffices
in the list-mask hypothesis, where m = R + log(4n).
This gives explicit joint control of tolerance and tail.
-/

noncomputable section
namespace Bounds562.Star.Copies
open Finset Real Split
open scoped Classical

variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
  {μ : Law V} {σ : Law X} {τ : Law Y}
  {a b c d e H L M R q δ η : ℝ} {k m n p : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I] {E D : Finset I}
  {S : I → Law X} {F : I → X → V → ℝ}

def sharp (q : ℝ) (n : ℕ) (L b R : ℝ) :=
  (2*(q+2)*margin n R + 4)*(2*n*L + 1 - log b) + margin n R

lemma price_le (h : 0 < q) (d : 0 < n) (v : 0 < b) (l : b ≤ 1)
    (w : 0 ≤ L) (r : 0 ≤ R) :
    price q n L b R ≤ sharp q n L b R := by
  have u := order_size h d r
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [u])
    (loss_nonneg n v l w)) le_rfl

theorem Suite.sharp_bound (t : Suite μ S F n L b H) (d : 0 < n)
    (v : 0 < b) (l : b ≤ 1) (r : 0 ≤ R)
    (y : (6*margin n R+4)*(2*n*L+1-log b)+margin n R ≤ H) :
    pr (productLaw S) (exception μ (kernel F) (large μ F b) b (16*(n:ℝ)^3*b)) ≤ exp (-R) := by
  apply t.cubic_bound v l d
  refine (price_le zero_lt_one d v l t.logcap r).trans ?_
  unfold sharp
  linarith only [y]

theorem pair_bound (μ : Law V) (S : I → Law X) (F : I → X → V → ℝ)
    (g : Fintype.card I = n) (h : 0 < n) (v : 0 < b) (w : b ≤ 1)
    (d : 0 ≤ δ) (l : δ ≤ L) (s : 4*(n+1)*δ ≤ b) (r : 0 ≤ R)
    (u : ∀ i x t, 0 ≤ F i x t ∧ F i x t ≤ exp L)
    (a : ∀ i, Rectangle μ (S i) (F i) (1+δ) (exp (-H)))
    (y : sharp (tune n) n L b R + overhead n L ≤ H) :
    pr (productLaw S) (exception μ (kernel F) (large μ F b) b (12*(n:ℝ)^2*b)) ≤ exp (-R) :=
  fine μ S F g h v w d l s u a ((add_le_add
    (price_le (by unfold tune; positivity) h v w (d.trans l) r) le_rfl).trans y)

#print axioms price_le
#print axioms Suite.sharp_bound
#print axioms pair_bound
end Bounds562.Star.Copies
