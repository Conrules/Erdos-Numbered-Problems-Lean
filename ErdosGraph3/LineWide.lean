import ErdosGraph3.LineWideArithmetic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Find

/-!
# Larger savings from blocks of length L

For j ≥ 7 we take the largest L for which L⌈log₂(76L)⌉ ≤ j.
The mean square bias and moment growth arguments are uniform
in L. The resulting budget is L/(5·16^j).
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

def stride (L : ℕ) := Nat.clog 2 (76*L)
def multiplier (j : ℕ) := Nat.findGreatest (fun L => L*stride L ≤ j) j

theorem stride_large (L : ℕ) : 76*L ≤ 2^stride L := Nat.le_pow_clog (by decide) _

theorem stride_pos {L : ℕ} (h : 1 ≤ L) : 0 < stride L := by
  by_contra! f
  have m := stride_large L
  rw [show stride L = 0 by omega,pow_zero] at m
  omega

theorem stride_factor {j L : ℕ} (hl : 1 ≤ L) (fit : L*stride L ≤ j) :
    76*(L:ℝ) ≤ (1+1/(L:ℝ))^j := by
  have hp : 0 < (L:ℝ) := Nat.cast_pos.mpr hl
  have hr : 0 ≤ 1/(L:ℝ) := by positivity
  have a : (2:ℝ) ≤ (1+1/(L:ℝ))^L := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/(L:ℝ) by linarith only [hr]) L
    rw [mul_one_div,div_self hp.ne'] at h
    linarith only [h]
  have e : 76*(L:ℝ) ≤ (2:ℝ)^stride L := by exact_mod_cast stride_large L
  refine e.trans ((pow_le_pow_left₀ (by norm_num) a (stride L)).trans ?_)
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by linarith only [hr]) fit

theorem save_wide {j L : ℕ} (hj : 7 ≤ j) (hl : 1 ≤ L) (fit : L*stride L ≤ j) :
    Saving j L 5 := by
  obtain ⟨c,x⟩ := economies hj
  have ul : L ≤ j := (Nat.le_mul_of_pos_right _ (stride_pos hl)).trans fit
  have v : (L:ℝ) ≤ j := by exact_mod_cast ul
  have p : (1:ℝ) ≤ L := by exact_mod_cast hl
  have h : (0:ℝ) < L := by linarith only [p]
  have a : 512*(L:ℝ) ≤ 4^j := by linarith only [v,c]
  have z := budget_eq j L 5 (by decide)
  norm_num only [Nat.cast_ofNat] at z
  have t : (5:ℝ)*(4^j)^2*budgetAt j L 5 = L := by
    rw [← pow_mul,mul_comm j,pow_mul,show (4:ℝ)^2=16 by norm_num]
    exact z
  have n : 0 ≤ budgetAt j L 5 := by unfold budgetAt; positivity
  obtain ⟨b,e,m⟩ := short_products p a n t
  have f := force_wide p n t b x
  rw [← pow_mul,mul_comm j,pow_mul,show (4:ℝ)^2=16 by norm_num] at f
  refine ⟨4*L,1/(19*L),1+1/L,m,by positivity,?_,by positivity,
    f,?_,?_⟩
  · linarith only [a,p]
  · exact ratio_minimum p n e (by rw [mul_one_div,div_self (by positivity)]) le_rfl le_rfl
  linarith only [p,z,stride_factor hl fit]
#print axioms stride_factor
#print axioms save_wide
end Bounds934
