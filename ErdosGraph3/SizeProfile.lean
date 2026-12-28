import ErdosGraph3.SizeNeighbour
import ErdosGraph3.SizePrune

/-!
# Coupled independent set estimates

The cap is needed only within S. This allows one to use a degree-dependent
cap obtained from the high-degree core of an arbitrary target.
-/

noncomputable section
namespace Bounds567
open Finset SimpleGraph
open scoped Classical

open Real

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
  {x : V} {k D N : ℕ} {y : ℝ}

lemma profile (eq : Fintype.card V = N) (no : ¬ H5 ⊑ G)
    (sz : N ≤ 2 * #S) (low : load G x ≤ 4*N) (de : deg G S x = D)
    (red : ∀ v ∈ S, deg G S v ≤ D) (hk : 2 ≤ k) (cap : Cap G S k)
    (hy : 1 ≤ y) :
    (1 + log y) * (N : ℝ) ≤ 2*k * (y * (2 + k) + 2 * D) ∧
    ∃ l : ℝ, 0 ≤ l ∧ (D : ℝ) * l^2 ≤ 12*N ∧
      (1 + log y) * (D : ℝ) ≤ 2*k * (3*y + 2*l) := by
  have yp : 0 < y := by linarith
  have lg := log_nonneg hy
  have ln := log_le_sub_one_of_pos yp
  constructor
  · have u := red_order no cap hk red hy
    have s : (N : ℝ) ≤ 2*(#S : ℝ) := by exact_mod_cast sz
    linarith only [u,mul_le_mul_of_nonneg_left s (show 0 ≤ 1+log y by linarith),
      mul_le_mul_of_nonneg_left ln (Nat.cast_nonneg (α := ℝ) k)]
  by_cases h : D = 0
  · refine ⟨0,le_rfl,by simp,?_⟩
    rw [h,Nat.cast_zero,mul_zero]
    positivity
  obtain ⟨B,sub,s,L,ld,redB⟩ := second_prune eq low (near G S x)
    (fun _ hv => (mem_near.mp hv).2) de (Nat.pos_of_ne_zero h)
  refine ⟨L,Nat.cast_nonneg _,by exact_mod_cast ld,?_⟩
  have v := red_second_order no (cap.restrict (sub.trans near_subset))
    (p := x) (fun _ hv => (mem_near.mp (sub hv)).2) redB hy
  have b : (D : ℝ) ≤ 2*(#B : ℝ) := by exact_mod_cast s
  linarith only [v,mul_le_mul_of_nonneg_left b (show 0 ≤ 1+log y by linarith),
    mul_le_mul_of_nonneg_left ln (Nat.cast_nonneg (α := ℝ) k)]

#print axioms profile
end Bounds567
