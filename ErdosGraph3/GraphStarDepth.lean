import ErdosGraph3.GraphStarMasked

/-!
# Allowable local exception for a prescribed root tolerance

Use depth n L ε R instead of R in the star estimate. This
pays for all remaining factors on the exceptional set, while
the total multiplicative loss only uses 4na ≤ ε.
-/

noncomputable section
namespace Bounds562.Star.Graph
open Finset Real Split
open scoped Classical

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
  {S : I → Law X} {T : I → I → X → X → ℝ}
  {E : Finset I} {i : I}
  {L H R δ ε b a c d e A B : ℝ} {n : ℕ}

variable {M : (I → X) → ℝ}

variable {r : I → ℕ}

def depth (n : ℕ) (L ε R : ℝ) := n*(n*L)+n*L+R+log (8*n/ε)

lemma fee_bound (v : 0 < n) (t : 0 < ε) (L R : ℝ) :
    n * fee n L (depth n L ε R) = ε/8*exp (-R) := by
  rw [fee,depth,show n*(n*L)+n*L-(n*(n*L)+n*L+R+log (8*n/ε)) = -R-log (8*n/ε)
    by ring,exp_sub,exp_log (by positivity)]
  field_simp

lemma small_error (v : 0 < n) (t : 0 < ε) (s : ε ≤ 1) (a₀ : 0 ≤ a)
    (a₁ : 4*n*a ≤ ε) {k : ℕ} (q : k ≤ n) {x : ℝ} (x₀ : 0 ≤ x) (L R : ℝ) :
    error k a (fee n L (depth n L ε R)) x ≤ ε/2*x + ε/4*exp (-R) := by
  have r : (k:ℝ) ≤ n := by exact_mod_cast q
  have z : (1+a)^k ≤ 1+ε/2 := by
    apply (pow_le_pow_left₀ (by positivity) (show 1+a ≤ exp a by
      simpa [add_comm] using add_one_le_exp a) k).trans
    rw [←exp_nat_mul]
    exact exp_cut t s (by linarith only [a₁,mul_le_mul_of_nonneg_right r a₀])
  unfold error
  apply add_le_add (mul_le_mul_of_nonneg_right (by linarith only [z]) x₀)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul r (z.trans (show 1+ε/2 ≤ 2 by
    linarith only [s])) (by positivity) (by positivity)) (exp_pos _).le).trans ?_
  have hb := fee_bound v t L R
  unfold fee at hb
  linarith only [hb]

theorem root_test (l : 0 ≤ L) (v : 0 < n) (g : Fintype.card I = n)
    (t : 0 < ε) (s : ε ≤ 1) (a₀ : 0 ≤ a) (a₁ : 4*n*a ≤ ε)
    (w : Ordered T E r) (u : Local S T E L a (depth n L ε R)) (d : Roots E M)
    (h : ∀ x, 0 ≤ M x ∧ M x ≤ 1) :
    |mean (productLaw S) (fun x => M x * density S T E x) - mean (productLaw S) M| ≤
      ε/2 * mean (productLaw S) M + ε/4 * exp (-R) := by
  rw [←tested S T d]
  exact (masked l a₀ g w u d h).trans
    (small_error v t s a₀ a₁ ((card_le_univ E).trans g.le)
      (mean_nonneg _ (fun x => (h x).1)) L R)

#print axioms fee_bound
#print axioms small_error
#print axioms root_test
end Bounds562.Star.Graph
