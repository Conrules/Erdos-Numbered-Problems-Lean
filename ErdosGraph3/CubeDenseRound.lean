import ErdosGraph3.CubeDenseCurve

/-!
# From exact grid points to a uniform upper bound

Use the previous grid point for the number of missing edges.
The resulting density meets the requested threshold. The
rounded second moment contributes at most one unit of n to
the square count scaled by eight over 2^n.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Dense

variable {n m a : ℕ} {f : Rules (Fin n)} {H : Graph n}

variable {p η : ℝ}

theorem approx {s : ℝ} (n a : ℕ) (hp : 3/4 ≤ p)
    (hs : 0 ≤ s) (u : s ≤ (1-p)*n) (v : (1-p)*n - s ≤ 1/4) :
    bound n a s ≤ curve p * n * ((n:ℝ)-1) + n := by
  have r : 0 ≤ (1-p)*n := hs.trans u
  have t : 0 ≤ 4*(n:ℝ) - 3*((1-p)*n) := by
    linarith only [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) n),
      Nat.cast_nonneg (α := ℝ) n]
  have h := mul_le_mul_of_nonneg_right v t
  have d := mul_nonneg (sub_nonneg.mpr u) (by positivity : 0 ≤ 3*s+4)
  have b := mul_le_mul_of_nonneg_right hp r
  unfold bound slope curve
  linarith only [h,d,b,sq_nonneg (s-a),Nat.cast_nonneg (α := ℝ) a]

theorem grid_choice (n : ℕ) (hp : 3/4 ≤ p) (fp : p ≤ 1) :
    ∃ m ≤ n, (m:ℝ)/4 ≤ (1-p)*n ∧ (1-p)*n - (m:ℝ)/4 ≤ 1/4 := by
  let z := 4*((1-p)*n)
  have a : 0 ≤ z := mul_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr fp) (Nat.cast_nonneg _))
  have d : z ≤ n := by
    dsimp [z]
    linarith only [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) n)]
  have t := Nat.floor_le a
  have c := Nat.lt_floor_add_one z
  refine ⟨⌊z⌋₊,Nat.cast_le.mp (t.trans d),?_,?_⟩
  · change ((⌊z⌋₊ : ℕ) : ℝ) ≤ 4 * ((1-p)*n) at t
    linarith only [t]
  change 4 * ((1-p)*n) < (⌊z⌋₊ : ℝ) + 1 at c
  linarith only [c]

theorem upper_band (hn : 3 ≤ n) (hp : 3/4 ≤ p) (fp : p ≤ 1) (l : 1 ≤ η*((n:ℝ)-1)) :
    ∃ H : Graph n, H ≤ cube n ∧ p*n*2^(n-1) ≤ (H.edgeSet.ncard : ℝ) ∧
      (squareCount H : ℝ) ≤ (curve p + η)*squareCount (cube n) := by
  obtain ⟨m,u,a,b⟩ := grid_choice n hp fp
  refine ⟨graph n m,graph_sub _ _,?_,?_⟩
  · rw [edge_shift (by omega) (graph_sub n m),graph_rule,lift_mean hn u]
    exact a
  have t := approx n (m/4) hp (by positivity : 0 ≤ (m:ℝ)/4) a b
  have v : bound n (m/4) ((m:ℝ)/4) ≤ (curve p + η)*n*((n:ℝ)-1) := by
    linarith only [t,mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α := ℝ) n)]
  linarith only [mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ (2:ℝ)^n),
    graph_squares hn u,congrArg (fun y => (curve p+η)*y) (all_squares n)]

end Dense

#print axioms Dense.approx
#print axioms Dense.grid_choice
#print axioms Dense.upper_band
end Bounds86
