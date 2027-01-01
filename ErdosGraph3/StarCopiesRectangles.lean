import ErdosGraph3.StarCopiesExact

/-!
# From single pair tests to the faster whole-list estimates

The extra cost of converting rectangle tests to whole-list
masks is just (n+1)L + log(n+1). This uses the exact number
of positions after taking independent copies at a merge.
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

def overhead (n : ℕ) (L : ℝ) := (n+1)*L + log (n+1)

lemma envelope (h : k ≤ n+1) (l : 0 ≤ L)
    (y : c + overhead n L ≤ H) : k * exp (k*L-H) ≤ exp (-c) := by
  have j : (k:ℝ) ≤ n+1 := by exact_mod_cast h
  refine le_trans (mul_le_mul_of_nonneg_right j (exp_pos _).le) ?_
  have x : (n:ℝ)+1 = exp (log (n+1)) := (exp_log (by positivity)).symm
  rw [x,←exp_add,exp_le_exp]
  unfold overhead at y
  linarith only [y,mul_le_mul_of_nonneg_right j l]

theorem of_rectangles (μ : Law V) (S : I → Law X) (F : I → X → V → ℝ)
    (g : Fintype.card I = n) (v : 0 < b) (w : b ≤ 1) (d : 0 ≤ δ) (l : δ ≤ L)
    (s : 4*(n+1)*δ ≤ b) (u : ∀ i x t, 0 ≤ F i x t ∧ F i x t ≤ exp L)
    (a : ∀ i, Rectangle μ (S i) (F i) (1+δ) (exp (-H)))
    (y : c + overhead n L ≤ H) : Suite μ S F n L b c := by
  refine ⟨g,d.trans l,u,?_⟩
  intro E D h
  have t := exact_kernel μ S F (d.trans l) l u a
  have j : (↑(E.card+D.card:ℕ):ℝ) ≤ n+1 := by exact_mod_cast h
  exact Mask.of_test ((t E).combine (t D) l).test
    (exp_cut v w (by linarith only [mul_le_mul_of_nonneg_right j d,s]))
    (envelope h (d.trans l) y)

theorem fast (μ : Law V) (S : I → Law X) (F : I → X → V → ℝ)
    (g : Fintype.card I = n) (h : 0 < n) (v : 0 < b) (w : b ≤ 1)
    (d : 0 ≤ δ) (l : δ ≤ L) (s : 4*(n+1)*δ ≤ b)
    (u : ∀ i x t, 0 ≤ F i x t ∧ F i x t ≤ exp L)
    (a : ∀ i, Rectangle μ (S i) (F i) (1+δ) (exp (-H)))
    (y : price 1 n L b R + overhead n L ≤ H) :
    pr (productLaw S) (exception μ (kernel F) (large μ F b) b (16*(n:ℝ)^3*b)) ≤ exp (-R) :=
  (of_rectangles μ S F g v w d l s u a y).cubic_bound v w h le_rfl

theorem fine (μ : Law V) (S : I → Law X) (F : I → X → V → ℝ)
    (g : Fintype.card I = n) (h : 0 < n) (v : 0 < b) (w : b ≤ 1)
    (d : 0 ≤ δ) (l : δ ≤ L) (s : 4*(n+1)*δ ≤ b)
    (u : ∀ i x t, 0 ≤ F i x t ∧ F i x t ≤ exp L)
    (a : ∀ i, Rectangle μ (S i) (F i) (1+δ) (exp (-H)))
    (y : price (tune n) n L b R + overhead n L ≤ H) :
    pr (productLaw S) (exception μ (kernel F) (large μ F b) b (12*(n:ℝ)^2*b)) ≤ exp (-R) :=
  (of_rectangles μ S F g v w d l s u a y).quadratic_bound v w h le_rfl

#print axioms of_rectangles
#print axioms fast
#print axioms fine
end Bounds562.Star.Copies
