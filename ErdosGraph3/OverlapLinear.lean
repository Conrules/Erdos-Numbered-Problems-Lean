import ErdosGraph3.OverlapTargets

/-!
# A purely linear order bound for Erdős 567(iii)

A concrete case. For a target with m positive edges and no isolates,
suppose the maximum degree is at most √m and d⁵ ≤ (m log m)². Then
300000 m vertices suffice. The preceding general result also permits
every exponent strictly below 3/5 in the degree condition, with constants
depending on that exponent. All logarithms are natural.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} [Fintype V] [Fintype W]
  {N d k : ℕ} {p r K L : ℝ}

lemma factor_44 : factor 44 ≤ 300000 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 44/2^5)
  rw [log_div (by norm_num) (by norm_num),log_pow] at h
  unfold factor
  norm_num at h ⊢
  linarith only [h,log_two]

lemma threshold_mono {m X : ℝ} (hk : 32 ≤ k) (mp : 1 ≤ m) (u : m ≤ X)
    (f : factor k * m ≤ X) (lim : (d:ℝ)^5 ≤ (m*log m)^2) :
    factor k ^ 2 * (d:ℝ)^5 ≤ (X*log X)^2 := by
  have fp := factor_pos hk
  have cp : 0 < m := by linarith
  have xp := cp.trans_le u
  have nn := log_nonneg mp
  calc
    _ ≤ factor k ^ 2 * (m*log m)^2 := mul_le_mul_of_nonneg_left lim (sq_nonneg _)
    _ = (factor k * m * log m)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (mul_le_mul f (log_le_log cp u) nn xp.le) _

theorem erdos_567_h5_log_linear (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    {m : ℕ} (count : #H.edgeFinset = m) (mp : 0 < m) (active : ∀ x, ∃ y, H.Adj x y)
    (low : Degenerate H univ d) (lim : (d:ℝ)^5 ≤ ((m:ℝ)*log m)^2)
    (degree : ∀ x, (deg H univ x)^2 ≤ m) (order : 300000*m ≤ Fintype.card V) :
    H5 ⊑ G ∨ H ⊑ Gᶜ := by
  let X := (Fintype.card V:ℝ)
  have mr : (1:ℝ) ≤ m := by exact_mod_cast mp
  have u : (m:ℝ) ≤ X := by unfold X; exact_mod_cast (show m ≤ Fintype.card V by omega)
  have f : factor 44 * m ≤ X := (mul_le_mul_of_nonneg_right factor_44
    (Nat.cast_nonneg m)).trans (by unfold X; exact_mod_cast order)
  apply erdos_567_h5_max G H rfl (by omega) active (by omega) (show 32 ≤ 44 by decide)
    low (threshold_mono (by decide) mr u f lim) (sqrt_nonneg (m:ℝ))
  · change (√(m:ℝ))^(2*110) ≤ X^110
    rw [pow_mul,sq_sqrt (Nat.cast_nonneg m)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) u _
  intro x
  exact Real.le_sqrt_of_sq_le (by exact_mod_cast degree x)

#print axioms factor_44
#print axioms erdos_567_h5_log_linear
end Bounds567.Packing
