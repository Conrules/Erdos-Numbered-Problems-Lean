import ErdosGraph3.Q3Ramsey
import ErdosGraph3.SizeGeneral

/-!
# Explicit dependence on target degeneracy in the cube problem

For every real L ≥ 1 bounding the degeneracy, take the larger of 12m
and (6291457 L/(1+log L))^(5/2), rounded up. One may substitute √(2m)
for L. The constant is deliberately coarse.
-/

noncomputable section
namespace Bounds567.Cube
open Finset Real
open scoped Classical

open SimpleGraph Packing
variable {V W : Type*} [Fintype V] [Fintype W] {N d : ℕ} {L : ℝ}

lemma q3_threshold (one : 1 ≤ L)
    (size : (6291457*L/(1+log L))^((5:ℝ)/2) ≤ N) :
    0 < N ∧ 15728640*L ≤ (N:ℝ)^((2:ℝ)/5) * log N := by
  have lp : 0 < L := by linarith
  have hp : 0 < 1 + log L := by linarith [log_nonneg one]
  have a : 0 < 6291457*L/(1+log L) := by positivity
  have np := (Real.rpow_pos_of_pos a _).trans_le size
  refine ⟨by exact_mod_cast np,?_⟩
  let p := (N:ℝ)^((2:ℝ)/5)
  have pp : 0 < p := by unfold p; positivity
  have b := Real.rpow_le_rpow (Real.rpow_nonneg a.le _) size (by norm_num : (0:ℝ) ≤ 2/5)
  rw [← Real.rpow_mul a.le,show (5:ℝ)/2 * (2/5) = 1 by norm_num,Real.rpow_one,div_le_iff₀ hp] at b
  have f := log_le_sub_one_of_pos (div_pos lp pp)
  rw [log_div lp.ne' pp.ne'] at f
  have h := mul_le_mul_of_nonneg_right f pp.le
  rw [sub_mul (L/p),div_mul_cancel₀ _ pp.ne'] at h
  unfold p at h
  rw [Real.log_rpow np] at h
  linarith only [b,h]

theorem erdos_567_q3_target (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (eq : Fintype.card V = N) (active : ∀ x, ∃ y, H.Adj x y)
    (edges : 12 * #H.edgeFinset ≤ N) (low : Degenerate H univ d)
    (one : 1 ≤ L) (lim : (d:ℝ) ≤ L)
    (size : (6291457*L/(1+log L))^((5:ℝ)/2) ≤ N) : Q3 ⊑ G ∨ H ⊑ Gᶜ := by
  obtain ⟨pos,h⟩ := q3_threshold one size
  exact erdos_567_q3 G H eq pos active edges low (by linarith only [lim,h])

theorem erdos_567_q3_general (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (eq : Fintype.card V = N) (active : ∀ x, ∃ y, H.Adj x y)
    (nonempty : 0 < #H.edgeFinset) (edges : 12 * #H.edgeFinset ≤ N)
    (size : (6291457*√(2*(#H.edgeFinset:ℝ))/(1+log (√(2*(#H.edgeFinset:ℝ)))))^((5:ℝ)/2) ≤ N) :
    Q3 ⊑ G ∨ H ⊑ Gᶜ := by
  have one : (1:ℝ) ≤ 2 * #H.edgeFinset := by exact_mod_cast show 1 ≤ 2 * #H.edgeFinset by omega
  apply erdos_567_q3_target G H eq active edges (sqrt_degeneracy H)
    (by simpa using Real.sqrt_le_sqrt one) _ size
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast Nat.le_sqrt'.mp (le_refl (Nat.sqrt (2 * #H.edgeFinset)))

#print axioms erdos_567_q3_target
#print axioms erdos_567_q3_general
end Bounds567.Cube
