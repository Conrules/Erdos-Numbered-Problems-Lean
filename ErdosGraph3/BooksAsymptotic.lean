import ErdosGraph3.BooksIncidence
import Mathlib.Combinatorics.Extremal.RuzsaSzemeredi
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Unconditional inputs for the gap problem

The explicit Behrend lower estimate and triangle removal are both
theorems of Mathlib. Its Ruzsa-Szemeredi number counts triangles,
so we multiply it by three when counting edges.
-/

noncomputable section
namespace Bounds600
open SimpleGraph Finset Real Filter
variable {n r : ℕ}

theorem lower_rs (n : ℕ) (hr : 2 ≤ r) :
    3*ruzsaSzemerediNumberNat n ≤ F n r := by
  obtain ⟨G,dec,sz,h⟩ := ruzsaSzemerediNumber_spec (α := Fin n)
  have b := (from_locally_linear h hr).bound_fin
  rw [edges_eq,h.card_edgeFinset,sz] at b
  exact b

theorem behrend (hn : 36 ≤ n) (hr : 2 ≤ r) :
    (3:ℝ)/32 * n^2 * exp (-4 * √(log n)) ≤ F n r := by
  let m := (n-3)/6
  have pm : 0 < m := by unfold m; omega
  have cm : (0:ℝ) < m := by positivity
  have le : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by unfold m; omega)
  have ml : (n:ℝ) ≤ 8*m := by exact_mod_cast (show n ≤ 8*m by unfold m; omega)
  have g : (36:ℝ) ≤ n := by exact_mod_cast hn
  have b : (n:ℝ)/4 ≤ n/3-2 := by linarith only [g]
  have c : (n:ℝ)/8 ≤ m := by linarith only [ml]
  have e : exp (-4 * √(log n)) ≤ exp (-4 * √(log m)) := by
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (Real.sqrt_le_sqrt (log_le_log cm le)) (by norm_num))
  have y := ruzsaSzemerediNumberNat_lower_bound n
  have f : (3:ℝ)*ruzsaSzemerediNumberNat n ≤ F n r := by exact_mod_cast lower_rs n hr
  calc
    _ = 3 * (((n:ℝ)/4)*(n/8)*exp (-4*√(log n))) := by ring
    _ ≤ 3 * (((n:ℝ)/3-2)*m*exp (-4*√(log m))) := by
      have := mul_le_mul b c (by positivity) ((by positivity : (0:ℝ) ≤ n/4).trans b)
      exact mul_le_mul_of_nonneg_left (mul_le_mul this e (by positivity)
        ((by positivity : (0:ℝ) ≤ (n:ℝ)/4*(n/8)).trans this)) (by norm_num)
    _ ≤ _ := (mul_le_mul_of_nonneg_left y (by norm_num : (0:ℝ) ≤ 3)).trans f

theorem F_subquad (hr : 2 ≤ r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (F n r : ℝ) < ε*n^2 := by
  classical
  have pr : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  let d := ε/(3*r)
  have pd : 0 < d := by unfold d; positivity
  have pos := triangleRemovalBound_pos pd
  obtain ⟨K,hK⟩ := exists_nat_gt ((r:ℝ)/triangleRemovalBound d)
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop 1] with n large hn
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have num := (div_lt_iff₀ pos).mp (hK.trans_le (Nat.cast_le.mpr large))
  obtain ⟨G,v,sz⟩ := extremizer n r
  have small : #(G.cliqueFinset 3) < triangleRemovalBound d * (Fintype.card (Fin n):ℝ)^3 := by
    have co : #(triangles G) ≤ n^2*r := by
      have g := v.triangle_upper
      rw [sz] at g
      have u := (F_cap n r).trans (Nat.choose_le_pow n 2)
      have l := Nat.mul_le_mul u (Nat.sub_le r 1)
      omega
    rw [triangles_eq] at co
    rw [Fintype.card_fin]
    calc
      _ ≤ (n:ℝ)^2*r := by exact_mod_cast co
      _ < (n:ℝ)^2*(n*triangleRemovalBound d) :=
        mul_lt_mul_of_pos_left num (by positivity)
      _ = _ := by ring
  obtain ⟨H,sub,dec,close,free⟩ := triangle_removal small
  have cost := v.delete_bound sub free
  have le := card_le_card (edges_mono sub)
  have weak : #(edges G) ≤ (#(edges G)-#(edges H))*r*3 :=
    cost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  have cast := (Nat.cast_le (α := ℝ)).mpr weak
  push_cast [Nat.cast_sub le] at cast
  rw [← sz,edges_eq]
  rw [edges_eq,edges_eq] at cast
  rw [Fintype.card_fin] at close
  push_cast at close
  calc
    _ ≤ _ := cast
    _ < d*(n:ℝ)^2*r*3 :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right close pr) (by norm_num)
    _ = _ := by unfold d; field_simp

#print axioms behrend
#print axioms F_subquad
end Bounds600
