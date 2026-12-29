import ErdosGraph3.ShortJumpComparison
import ErdosGraph3.SevenCosetThinning

/-!
# A necessary condition on a thirteen-edge minimizer

For eight vertices, once the host has at least 4^15 vertices,
a minimizing pattern must be bipartite and contain no K₃,₃.
The comparison below separates all failing patterns by the
same explicit inequality.
-/

noncomputable section
namespace Bounds766.Diagonal
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven Bounds766.Brown
open Bounds766.Growth Bounds766.Sampling
open scoped Classical

variable {n m k p : ℕ} {H : SimpleGraph (Fin k)}

lemma ex_thin (H : SimpleGraph (Fin k)) (h : 2 ≤ n) (v : n ≤ m) :
    extremalNumber m H*n*(n-1) ≤ extremalNumber n H*m*(m-1) := by
  have w := antitoneOn_extremalNumber_div_choose_two H h (h.trans v) v
  have r : (0:ℝ) < m.choose 2 := by exact_mod_cast Nat.choose_pos (h.trans v)
  have t : (0:ℝ) < n.choose 2 := by exact_mod_cast Nat.choose_pos h
  have e := (div_le_div_iff₀ r t).mp w
  rw [Nat.cast_choose_two,Nat.cast_choose_two] at e
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
  linarith only [e]

lemma cost_at_prime (no : ¬(H.IsBipartite ∧ No33 H)) (q : p.Prime)
    (u : 100 < p) (v : 2*p^3 ≤ n) : p^4*(p-1) ≤ extremalNumber n H := by
  obtain ⟨G,b,g,w⟩ := triple_host q (by omega) v
  exact w.trans (free_le fun e => no ⟨copy_bipartite b e,g.of_copy e⟩)

theorem triple_cost (no : ¬(H.IsBipartite ∧ No33 H)) (h : 3000000 ≤ n) :
    n^5 ≤ 60*(extremalNumber n H)^3 := by
  obtain ⟨q,p,u,a,b⟩ := brown_order h
  rcases le_total (2*q^3) n with v|v
  · exact padded_cube u.le a (cost_at_prime no p u v)
  have j := (Nat.mul_le_mul_right (n-1) (Nat.mul_le_mul_right n (cost_at_prime no p u le_rfl))).trans
    (ex_thin H (by omega) v)
  apply sampled_cube (by omega) b
  apply sampled_density u.le (by omega) (q^2) _ (by positivity)
  rwa [show (q^2)^2 = q^4 by ring,show 2*q*q^2 = 2*q^3 by ring]

lemma below_threshold (h : 1073741824 ≤ n) :
    60*(fixed n 8 13)^3 < n^5 := by
  let x := (n:ℝ)^((↑(15:ℕ):ℝ)⁻¹)
  have z : x^15 = n := Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by decide)
  have q : 4 ≤ x := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (by unfold x; positivity) (by decide : 15 ≠ 0)).mp
    rw [z]
    exact_mod_cast (show 4^15 ≤ n from h)
  have s : 60*(fixed n 8 13:ℝ)^3 < (n:ℝ)^5 := by
    have u := upper_thirteen q z
    have a : (fixed n 8 13:ℝ) ≤ 51/200*x^25 := by
      linarith only [u,mul_le_mul_of_nonneg_right q (show 0 ≤ x^24 by positivity)]
    rw [← z]
    linarith only [pow_le_pow_left₀ (by positivity) a 3,
      pow_pos (by linarith : 0 < x) 75]
  exact_mod_cast s

theorem restricted_minimizer {H : SimpleGraph (Fin 8)}
    (h : 1073741824 ≤ n) (u : extremalNumber n H ≤ fixed n 8 13) :
    H.IsBipartite ∧ No33 H := by
  by_contra f
  exact (below_threshold h).not_ge ((triple_cost f (by omega)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u _)))

#print axioms ex_thin
#print axioms triple_cost
#print axioms below_threshold
#print axioms restricted_minimizer
end Bounds766.Diagonal
