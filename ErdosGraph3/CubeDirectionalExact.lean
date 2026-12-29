import ErdosGraph3.CubeDirectionalDivisor

/-!
# The Bialostocki bound with errors and exact equality dimensions

All cube edge two-colorings are allowed, including those with
a two-to-two split on some faces. Compare the fully frustrated
equality criterion in L. Wang, arXiv:2611.14906, Proposition 5.4.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open Chroma Directional

variable {n : ℕ} {H : Graph n}

theorem erdos_86_directional_stability (h : H ≤ cube n) :
    2^n * (∑ i, loss (edgeRule H) i) ≤
      2 * Real.sqrt n * (2^n * (n+Real.sqrt n) - 4*(H.edgeSet.ncard:ℝ)) +
      8*n*(mono H:ℝ) := by
  rw [← edge_identity h]
  have t := mul_le_mul_of_nonneg_left (Directional.stability (edge_blind H))
    (show (0:ℝ) ≤ 2^n by positivity)
  linarith only [t,congrArg (fun a => (n:ℝ)*a) (all_faces H)]

theorem erdos_86_two_color_sqrt (h : H ≤ cube n) (a : mono H = 0) :
    4*(H.edgeSet.ncard:ℝ) ≤ 2^n*(n+Real.sqrt n) := by
  rw [← edge_identity h,add_comm (n:ℝ)]
  gcongr
  have q : (∑ i, bias (edgeRule H) i)^2 ≤ n := by
    have e := bounded (edge_blind H) (w := fun _ => 1) (fun _ => zero_le_one)
      (fun _ => le_rfl)
    have z := all_faces H
    rw [a,Nat.cast_zero,mul_zero] at z
    have v := (mul_eq_zero.mp z).resolve_left (by positivity)
    simpa [v] using e
  exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt q)

theorem erdos_86_two_color_equality (p : 0 < n) :
    (∃ H : Graph n, H ≤ cube n ∧ squareCount H = 0 ∧ squareCount (cube n \ H) = 0 ∧
      4*(H.edgeSet.ncard:ℝ) = 2^n*(n+Real.sqrt n)) ↔ ∃ k : ℕ, n = 4^k := by
  constructor
  · rintro ⟨H,h,s,t,e⟩
    exact four p h (by rw [mono,s,t,add_zero]) e
  rintro ⟨k,rfl⟩
  obtain ⟨H,h,e,s,t⟩ := erdos_86_mono_binary k
  refine ⟨H,h,s,t,?_⟩
  have sqr : Real.sqrt ((4:ℝ)^k) = 2^k := by
    rw [show (4:ℝ)^k = 2^k * 2^k by rw [← mul_pow]; norm_num,
      Real.sqrt_mul_self (by positivity)]
  rw [Nat.cast_pow,Nat.cast_ofNat,sqr]
  exact e

#print axioms erdos_86_directional_stability
#print axioms erdos_86_two_color_sqrt
#print axioms erdos_86_two_color_equality
end Bounds86
