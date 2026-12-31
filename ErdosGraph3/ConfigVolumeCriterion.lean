import ErdosGraph3.ConfigVolumeUpper

/-!
# Exponential order r versus a power saving

For every r ≥ 2 the product test gives the exact dichotomy
between o(n^r) and positive density. The second direction
already follows by testing host sizes divisible by r.
-/

noncomputable section
namespace Bounds1157.Volume
open Finset Filter Bounds1158 Bounds1157.Sample
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n q r s t u v : ℕ} {ε δ C : ℝ}
  {ι : Fin r × Fin q ↪ V} {D : Fin r → Finset (Fin q)} {U : Finset V}

theorem sparse (p : 2 ≤ r) (z : s ≤ volume r v) : Vanishes r v s r := by
  let q := v+2
  have i : 2 ≤ q := by omega
  have w : v ≤ r*q := by
    have y := Nat.mul_le_mul_right q (show 1 ≤ r by omega)
    omega
  have a : 0 < (q:ℝ)^(1-(r:ℝ)) := by
    have : 0 < q := by omega
    positivity
  have g : Tendsto (fun n : ℕ => (n:ℝ)^((q:ℝ)^(1-(r:ℝ)))) atTop atTop :=
    (tendsto_rpow_atTop a).comp tendsto_natCast_atTop_atTop
  apply vanishes_iff.mpr
  intro ε e
  filter_upwards [uniform_upper i (by norm_num : (0:ℝ) < 1),
    (g.const_mul_atTop e).eventually (eventually_ge_atTop 2),eventually_gt_atTop 0] with n u l h
  have b : (1:ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  have t := (Nat.cast_le.mpr (le_boxes (by omega) w z n) :
    (ex n r v s:ℝ) ≤ boxNumber n r q)
  refine t.trans ((le_mul_of_one_le_left (by positivity) b).trans ((u r p).trans ?_))
  rw [target,Real.rpow_sub (by positivity),Real.rpow_natCast,← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right l (show 0 ≤ (n:ℝ)^r by positivity)]

theorem positive_density (p : 0 < r) (z : volume r v < s) : ¬Vanishes r v s r := by
  intro h
  let c := (r:ℝ)^r
  have a : 0 < c := by unfold c; positivity
  obtain ⟨N,w⟩ := eventually_atTop.1
    (vanishes_iff.mp h (by positivity : 0 < 1/(2*c)))
  have k : N ≤ r*(N+1) := by nlinarith
  have t : ((N+1:ℕ):ℝ)^r ≤ 1/(2*c)*((↑(r*(N+1)):ℝ)^r) :=
    (by rw [← Nat.cast_pow]; exact (Nat.cast_le.mpr (dense_lower p z le_rfl)).trans (w _ k))
  rw [Nat.cast_mul,mul_pow] at t
  have b : 1/(2*c)*((r:ℝ)^r*((N+1:ℕ):ℝ)^r) = ((N+1:ℕ):ℝ)^r/2 := by
    change 1/(2*c)*(c*_) = _
    field_simp
  linarith only [t,b,show 0 < ((N+1:ℕ):ℝ)^r by positivity]

theorem criterion (p : 2 ≤ r) : Vanishes r v s r ↔ s ≤ volume r v :=
  ⟨fun h => le_of_not_gt (fun i => positive_density (by omega) i h),sparse p⟩

#print axioms sparse
#print axioms positive_density
#print axioms criterion
end Bounds1157.Volume
