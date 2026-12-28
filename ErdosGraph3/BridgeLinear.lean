import ErdosGraph3.BridgeInterface

/-!
# A logarithmic gain for the linear-size regime in Erdős 567(iii)

Let H have m edges, no isolates and degeneracy at most d. There is no
restriction on the maximum degree. It suffices to have N ≥ 36864 m,
N > 0 and 2097152² d⁵ ≤ (N log N)². In particular, d⁵ ≤ (m log m)²
gives a linear bound with explicit coefficient 2097152 for m > 0.
This remains a partial result for 567(iii).
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {B U I S : Finset V} {T A : Finset W} {x z : V} {N D F d : ℕ}
variable [Fintype V] [Fintype W] {q p r L k : ℝ}

lemma bridge_choice {X : ℝ} (one : 1 ≤ X)
    (lim : 2097152^2*(d:ℝ)^5 ≤ (X*log X)^2) :
    2916*(d:ℝ)^5 ≤ X^2 ∨ ∃ r : ℝ, BridgeRange X r d := by
  obtain ⟨r,rr,size⟩ := reserve_root one (by decide : 32 ≤ 128)
  have top : 16384^2*(d:ℝ)^5 ≤ (X*log r)^2 := by
    rw [show log X = 128*log r by rw [size,log_pow]; norm_num] at lim
    linarith only [lim]
  by_cases easy : 2916*(d:ℝ)^5 ≤ X^2
  · exact Or.inl easy
  have high : 128 ≤ log r := by
    by_contra! e
    have u := mul_le_mul_of_nonneg_left e.le (show 0 ≤ X by linarith)
    have v := pow_le_pow_left₀ (mul_nonneg (show 0 ≤ X by linarith) (log_nonneg rr)) u 2
    linarith only [v,top,easy,sq_nonneg X]
  exact Or.inr ⟨r,size,rr,high,(le_of_not_ge easy),top⟩

theorem erdos_567_h5_log_gain (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (eq : Fintype.card V = N) (pos : 0 < N) (active : ∀ x, ∃ y, H.Adj x y)
    (edges : 36864 * #H.edgeFinset ≤ N) (low : Degenerate H univ d)
    (lim : 2097152^2*(d:ℝ)^5 ≤ ((N:ℝ)*log N)^2) : H5 ⊑ G ∨ H ⊑ Gᶜ := by
  rcases bridge_choice (by exact_mod_cast pos) lim with sm | ⟨r,h⟩
  · exact erdos_567_h5 G H eq pos active (by omega) low (by exact_mod_cast sm)
  exact erdos_567_h5_route G H eq pos active edges low h.route

theorem erdos_567_h5_log_edges (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    {m : ℕ} (count : #H.edgeFinset = m) (mp : 0 < m) (active : ∀ x, ∃ y, H.Adj x y)
    (low : Degenerate H univ d) (lim : (d:ℝ)^5 ≤ ((m:ℝ)*log m)^2)
    (order : 2097152*m ≤ Fintype.card V) : H5 ⊑ G ∨ H ⊑ Gᶜ := by
  apply erdos_567_h5_log_gain G H rfl (by omega) active (by omega) low
  have mr : (1:ℝ) ≤ m := by exact_mod_cast mp
  have x : 2097152*(m:ℝ) ≤ Fintype.card V := by exact_mod_cast order
  have u : (m:ℝ) ≤ Fintype.card V := by linarith
  have nn := log_nonneg mr
  calc
    _ ≤ 2097152^2 * ((m:ℝ)*log m)^2 := mul_le_mul_of_nonneg_left lim (by positivity)
    _ = (2097152 * (m:ℝ) * log m)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (mul_le_mul x (log_le_log (by linarith) u) nn (Nat.cast_nonneg _)) _

#print axioms bridge_choice
#print axioms erdos_567_h5_log_gain
#print axioms erdos_567_h5_log_edges
end Bounds567.Packing
