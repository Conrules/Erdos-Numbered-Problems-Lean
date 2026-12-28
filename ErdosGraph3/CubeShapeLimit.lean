import ErdosGraph3.CubeShapeOrdinary
import ErdosGraph3.CubeDenseLimit

/-!
# Existence of a limit for every density threshold

The infimum with replacement describes the limiting minimum
fraction of ordinary squares. The upper bound holds in every
sufficiently large dimension, without a divisibility condition.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Shape

variable {m n d : ℕ} {f : Rules (Fin m)} {g : Rules (Fin n)}
  {i j : Fin n} {p q : ℝ}

open Bounds86.Dense

variable {H : Graph n} {η : ℝ}

open Filter

def Band (p q η : ℝ) (n : ℕ) :=
  (∀ H : Graph n, H ≤ cube n → p*n*2^(n-1) ≤ (H.edgeSet.ncard : ℝ) →
    (q-η)*squareCount (cube n) ≤ (squareCount H : ℝ)) ∧
  (∃ H : Graph n, H ≤ cube n ∧ p*n*2^(n-1) ≤ (H.edgeSet.ncard : ℝ) ∧
    (squareCount H : ℝ) ≤ (q+η)*squareCount (cube n))

theorem large (a : ℝ) (z : 0 < η) : ∀ᶠ n : ℕ in atTop, a ≤ η*((n:ℝ)-1) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (a/η)
  filter_upwards [eventually_ge_atTop (m+1)] with n hn
  have v : (m:ℝ) ≤ (n:ℝ)-1 :=
    le_sub_iff_add_le.mpr (by exact_mod_cast hn)
  linarith only [(div_lt_iff₀ z).mp hm,mul_le_mul_of_nonneg_left v z.le]

theorem limit (hp : p ≤ 1) (z : 0 < η) : ∀ᶠ n : ℕ in atTop, Band p (profile p) η n := by
  obtain ⟨m,hm,h⟩ := approximate hp (show profile p < profile p + η/2 by linarith)
  filter_upwards [eventually_ge_atTop m,large 1 z,large (profile p+η/2+2*m) (half_pos z)]
    with n hn a b
  have hn' := hm.trans_le hn
  refine ⟨fun _ s e => Shape.lower hn' hp s e a,?_⟩
  obtain ⟨g,t,u,w⟩ := h n hn
  have r := Shape.upper hn' t u w b
  rwa [show profile p + η/2 + η/2 = profile p+η by ring] at r

theorem square_pos (hn : 2 ≤ n) : (0:ℝ) < squareCount (cube n) := by
  have u : (1:ℝ) < n := by exact_mod_cast hn
  have w : (0:ℝ) < 2^n*n*((n:ℝ)-1) :=
    mul_pos (by positivity) (sub_pos.mpr u)
  linarith only [w,all_squares n]

theorem compare {r : ℝ} (hn : 2 ≤ n) (u : Band p q η n) (v : Band p r η n) :
    q ≤ r + 2*η := by
  obtain ⟨H,h,e,t⟩ := v.2
  have a := (mul_le_mul_iff_left₀ (square_pos hn)).mp ((u.1 H h e).trans t)
  linarith only [a]

theorem unique {r : ℝ}
    (u : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, Band p q η n)
    (v : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, Band p r η n) : q = r := by
  by_contra h
  have z : 0 < |q-r|/4 := div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (by norm_num)
  obtain ⟨n,hn,a,b⟩ := ((eventually_ge_atTop 2).and ((u _ z).and (v _ z))).exists
  have x := compare hn a b
  have y := compare hn b a
  rcases le_total r q with e|e
  · rw [abs_of_nonneg (sub_nonneg.mpr e)] at x z
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr e)] at y z
  linarith

theorem high (v : 3/4 ≤ p) (hp : p ≤ 1) : profile p = curve p :=
  unique (fun _ z => limit hp z) (fun η z =>
    (erdos_86_dense_limit η z).mono fun _ h => h p v hp)

end Shape

#print axioms Shape.limit
#print axioms Shape.unique
#print axioms Shape.high
end Bounds86
