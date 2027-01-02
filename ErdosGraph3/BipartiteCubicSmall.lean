import ErdosGraph3.BipartiteCubicLimit

/-!
# Feeding the estimate for covers back into the construction

For any fixed b greater than one, an internal palette of
at most b times the cube root of r suffices for all large r.
-/

noncomputable section
namespace Bounds558.Cubic
open Finset SimpleGraph Real
open scoped Classical

open Bounds766.PrimeWindow Filter
open scoped Topology
variable {k n s q r p t : ℕ} {a b c d u v : ℝ}

open Moment (R forced ceiling)

open Bounds1158

theorem small (w : 1 < b) :
    ∀ᶠ r : ℕ in atTop, ∃ s : ℕ, (s:ℝ) ≤ b*scale r 3 1 ∧ Admits r s := by
  obtain ⟨a,u,v⟩ := exists_between w
  have t : 0 < a := by linarith
  have l : 1/a^3 < 1 := by
    rw [div_lt_iff₀ (by positivity),one_mul]
    exact one_lt_pow₀ u (by decide)
  obtain ⟨N,h⟩ := eventually_atTop.1 (arrays l)
  have g : Tendsto (fun n : ℕ => scale n 3 1) atTop atTop := by
    simp only [scale_one]
    exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < (↑(3:ℕ):ℝ)⁻¹)).comp
      tendsto_natCast_atTop_atTop
  filter_upwards [(g.const_mul_atTop t).eventually_ge_atTop N,
    (g.const_mul_atTop (sub_pos.mpr v)).eventually_ge_atTop 1] with r i j
  let x := scale r 3 1
  have d : 0 ≤ x := by unfold x scale; positivity
  have q : 0 < b := by linarith
  let s := ⌊b*x⌋₊
  have e : a*x ≤ (s:ℝ) := by
    change 1 ≤ (b-a)*x at j
    have p : b*x < (s:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [p,j]
  have y : (N:ℝ) ≤ s := i.trans e
  obtain ⟨n,m,f⟩ := h s (by exact_mod_cast y)
  have z := pow_le_pow_left₀ (by positivity) e 3
  rw [mul_pow,show x^3 = (r:ℝ) from root _ (by decide)] at z
  have o : (r:ℝ) ≤ 1/a^3 * (s:ℝ)^3 := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm]
    exact z
  exact ⟨s,Nat.floor_le (by positivity : 0 ≤ b*x),m.shrink
    (by exact_mod_cast o.trans f.le) le_rfl⟩

theorem recursive (w : 1 < b) :
    ∀ᶠ r : ℕ in atTop, IsPrimePow (r+1) →
      ∃ s : ℕ, (s:ℝ) ≤ b*scale r 3 1 ∧ ((r+1)^2+1)*r < R (r+s) 3 3 := by
  filter_upwards [small w] with r h
  obtain ⟨s,e,z⟩ := h
  exact fun p => ⟨s,e,finite_lower p z le_rfl⟩

#print axioms small
#print axioms recursive
end Bounds558.Cubic
