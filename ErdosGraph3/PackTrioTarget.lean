import ErdosGraph3.PackTrio
import ErdosGraph3.SizeGeneral

/-!
# A two-parameter bound for Erdős 567(ii)

For degeneracy at most L ≥ 1 the sufficient order is the larger of 12m and
(10241 L/(1+log L))³, rounded up. This separates the dependence on the
number of edges from that on degeneracy. Take L = √(2m) for the general bound.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W] {N d : ℕ} {L : ℝ}

lemma cube_threshold (one : 1 ≤ L) (size : (10241*L/(1+log L))^3 ≤ N) :
    30720*L ≤ (N:ℝ)^((1:ℝ)/3) * log N := by
  have lp : 0 < L := by linarith
  have hp : 0 < 1 + log L := by linarith [log_nonneg one]
  have np : (0:ℝ) < N := lt_of_lt_of_le (by positivity) size
  let p := (N:ℝ)^((1:ℝ)/3)
  have pp : 0 < p := by unfold p; positivity
  have e : p^3 = N := by
    unfold p
    rw [← Real.rpow_mul_natCast np.le]
    norm_num
  have f : 10241*L ≤ (1+log L)*p := by
    rw [mul_comm (1 + log L),← div_le_iff₀ hp]
    by_contra! bad
    exact (pow_lt_pow_left₀ bad pp.le (by decide : 3 ≠ 0)).not_ge (size.trans_eq e.symm)
  have b := log_le_sub_one_of_pos (div_pos lp pp)
  rw [log_div lp.ne' pp.ne'] at b
  have h := mul_le_mul_of_nonneg_right b pp.le
  rw [sub_mul (L/p),div_mul_cancel₀ _ pp.ne'] at h
  change 30720*L ≤ p * log N
  rw [← e,log_pow]
  norm_num
  linarith only [f,h]

theorem erdos_567_k33_target (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (eq : Fintype.card V = N) (active : ∀ x, ∃ y, H.Adj x y)
    (edges : 12 * #H.edgeFinset ≤ N) (low : Degenerate H univ d)
    (one : 1 ≤ L) (lim : (d:ℝ) ≤ L)
    (size : (10241*L/(1+log L))^3 ≤ N) : K33 ⊑ G ∨ H ⊑ Gᶜ := by
  have hp : 0 < 1 + log L := by linarith [log_nonneg one]
  have v : 2 ≤ 10241*L/(1+log L) := by
    rw [le_div_iff₀ hp]
    linarith [log_le_sub_one_of_pos (by linarith : 0 < L)]
  have u : (2:ℝ)^3 ≤ N :=
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) v 3).trans size
  have s : 2 ≤ N := by
    have e : 2^3 ≤ N := by exact_mod_cast u
    omega
  exact erdos_567_k33 G H eq s active edges low (by linarith only [lim,cube_threshold one size])

theorem erdos_567_k33_general (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (eq : Fintype.card V = N) (active : ∀ x, ∃ y, H.Adj x y)
    (nonempty : 0 < #H.edgeFinset) (edges : 12 * #H.edgeFinset ≤ N)
    (size : (10241 * √(2*(#H.edgeFinset:ℝ))/(1+log (√(2*(#H.edgeFinset:ℝ)))))^3 ≤ N) :
    K33 ⊑ G ∨ H ⊑ Gᶜ := by
  have one : (1:ℝ) ≤ 2 * #H.edgeFinset := by exact_mod_cast show 1 ≤ 2 * #H.edgeFinset by omega
  apply erdos_567_k33_target G H eq active edges (sqrt_degeneracy H)
    (by simpa using Real.sqrt_le_sqrt one) _ size
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast Nat.le_sqrt'.mp (le_refl (Nat.sqrt (2 * #H.edgeFinset)))

#print axioms erdos_567_k33_target
#print axioms erdos_567_k33_general
end Bounds567.Packing
