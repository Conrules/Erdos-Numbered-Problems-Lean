import ErdosGraph3.CubeMinusEdgeUpper
import ErdosGraph3.FanPathGap

/-!
# Erdős 766. A sharp equivalent at eight vertices and eleven edges

Both the minimum over all eight-vertex eleven-edge graphs and
the extremal number of the cube minus an edge are asymptotic
to (√2/2) n^(3/2). The estimates hold along the full sequence
of positive orders. The limit does not assert that the cube
minus an edge is an exact minimizer.
-/

noncomputable section
namespace Bounds766.EdgeCube
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

open Filter Real
open scoped ENat Topology
variable {c : ℝ}

lemma minimum_le_cube (n : ℕ) :
    (minExtremalNumber n 8 11).toNat ≤ extremalNumber n cutCube := by
  obtain ⟨H,_,e⟩ := minimum n (k := 8) (l := 11) (by decide)
  rw [← e,ENat.toNat_natCast]
  exact_mod_cast e.le.trans (by_pattern _ cut_size)

lemma cube_eventual (h : √2/2 < c) :
    ∀ᶠ n : ℕ in atTop, (extremalNumber n cutCube:ℝ) < c*n*√(n:ℝ) := by
  have t : Tendsto (fun n : ℕ => √(√(n:ℝ))) atTop atTop :=
    tendsto_sqrt_atTop.comp Leading.sqrt_large
  have r := t.const_mul_atTop (sub_pos.mpr h)
  filter_upwards [eventually_gt_atTop (0:ℕ),r.eventually (eventually_gt_atTop 504)]
    with n hn b
  change 504 < (c-√2/2)*√(√(n:ℝ)) at b
  have i := mul_lt_mul_of_pos_right b (show 0 < √(√(n:ℝ)) by positivity)
  rw [mul_assoc (c-√2/2),← sq,sq_sqrt (sqrt_nonneg _)] at i
  linarith only [extremal_upper n,mul_lt_mul_of_pos_right i (show 0 < (n:ℝ) by positivity)]

lemma sandwich {f : ℕ → ℕ}
    (lo : ∀ n, (minExtremalNumber n 8 11).toNat ≤ f n)
    (hi : ∀ n, f n ≤ extremalNumber n cutCube) :
    Tendsto (fun n : ℕ => (f n:ℝ)/(n*√(n:ℝ))) atTop (𝓝 (√2/2)) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro c h
    obtain ⟨a,u,v⟩ := exists_between h
    filter_upwards [eventually_gt_atTop (0:ℕ),Fan.eleven_eventual v] with n hn t
    apply lt_of_lt_of_le u
    rw [le_div_iff₀ (by positivity),← mul_assoc]
    exact t.trans (Nat.cast_le.mpr (lo n))
  intro c h
  filter_upwards [eventually_gt_atTop (0:ℕ),cube_eventual h] with n hn t
  rw [div_lt_iff₀ (by positivity),← mul_assoc]
  exact lt_of_le_of_lt (Nat.cast_le.mpr (hi n)) t

theorem erdos_766_eleven :
    Tendsto (fun n : ℕ => ((minExtremalNumber n 8 11).toNat:ℝ)/(n*√(n:ℝ)))
      atTop (𝓝 (√2/2)) :=
  sandwich (f := fun n => (minExtremalNumber n 8 11).toNat) (fun _ => le_rfl) minimum_le_cube

theorem cube_minus_edge_limit :
    Tendsto (fun n : ℕ => (extremalNumber n cutCube:ℝ)/(n*√(n:ℝ))) atTop (𝓝 (√2/2)) :=
  sandwich (f := fun n => extremalNumber n cutCube) minimum_le_cube (fun _ => le_rfl)

#print axioms minimum_le_cube
#print axioms cube_eventual
#print axioms erdos_766_eleven
#print axioms cube_minus_edge_limit
end Bounds766.EdgeCube
