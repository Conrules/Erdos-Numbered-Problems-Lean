import ErdosGraph3.RainbowCutThreshold

/-!
# Erdős 810. A uniform half-density bound on all rectangles

We give a finite proof by repeated removal of disjoint
column sets. No limiting kernel or triangle removal is
needed for the partial Latin array assertion.

For a related graphon half-density lemma for the shadows
of linear triple systems, see P. Wu and Q. Peng,
Shadow densities and improved bounds for the Brown–Erdős–Sós
(k+3,k)-problem, Lemma 1, December 2026,
https://doi.org/10.5281/zenodo.25067086 .
-/

noncomputable section
namespace Bounds810.Cuts
open Finset SimpleGraph Filter
open scoped Classical

variable {X Y : Type*} {n : ℕ} {R : X → Y → Prop} {c : X → Y → Fin n}
  {A S D : Finset X} {B T C : Finset Y} {i : Fin n}
  {θ r μ ρ ε δ : ℝ}

theorem finite_cut (pt : 0 < θ) (pr : 0 < r) (L : Latin R c)
    (k : ℕ) (pd : 0 < δ) (s : threshold θ r k δ ≤ n)
    (a : #A ≤ n) (b : #B ≤ n) :
    2*weight R A B ≤ (#A:ℝ)*#B + (θ+2*r+(ratio θ r)^k+δ)*n^2 := by
  have h := iterate pt pr L k pd s A B b
  have u : (#A:ℝ)*#B ≤ (n:ℝ)^2 := by rw [sq]; exact_mod_cast Nat.mul_le_mul a b
  have v : (n:ℝ)*#A ≤ (n:ℝ)^2 := by rw [sq]; exact_mod_cast Nat.mul_le_mul_left n a
  have p := ratio_pos pt pr
  unfold excess at h
  linarith only [h,mul_le_mul_of_nonneg_left u pt.le,
    mul_le_mul_of_nonneg_left v (show 0 ≤ 2*r + (ratio θ r)^k by positivity)]

theorem half_density (p : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {X Y : Type} {R : X → Y → Prop} {c : X → Y → Fin n},
      Latin R c → ∀ (A : Finset X) (B : Finset Y), #A ≤ n → #B ≤ n →
        2*weight R A B ≤ (#A:ℝ)*#B + ε*n^2 := by
  have t : 0 < ε/4 := by positivity
  have r : 0 < ε/8 := by positivity
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one t (ratio_lt t r)
  obtain ⟨m,e⟩ := exists_nat_gt (threshold (ε/4) (ε/8) k (ε/4))
  filter_upwards [eventually_ge_atTop m] with n hn
  intro X Y R c L A B a b
  have h := finite_cut t r L k t (e.le.trans (Nat.cast_le.mpr hn)) a b
  linarith only [h,mul_le_mul_of_nonneg_right hk.le (sq_nonneg (n:ℝ))]

#print axioms finite_cut
#print axioms half_density
end Bounds810.Cuts
