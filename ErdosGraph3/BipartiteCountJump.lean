import ErdosGraph3.WengerRange
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Strict gaps when two proven growth orders differ

For the fixed-pattern problem we compare the original extended
natural numbers. Any prescribed constant multiplier is eventually
beaten. The same comparison holds for the source threshold.
-/

noncomputable section
namespace Bounds766.Count
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven Bounds766.Brown Bounds766.Growth
open scoped Classical

open Asymptotics Filter
open scoped ENat
variable {r s : ℝ} {k l a b : ℕ}

theorem power_gap (h : r < s) :
    (fun n : ℕ => (n:ℝ)^r) =o[atTop] fun n : ℕ => (n:ℝ)^s := by
  apply IsLittleO.of_bound
  intro c hc
  have z : Tendsto (fun n : ℕ => (n:ℝ)^(s-r)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop
  filter_upwards [z.eventually (eventually_ge_atTop c⁻¹),eventually_gt_atTop 0] with n w hn
  have p : (0:ℝ) < n := by positivity
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  rw [Real.rpow_sub p] at w
  rw [← div_le_iff₀' hc]
  rwa [div_eq_inv_mul,← le_div_iff₀ (Real.rpow_pos_of_pos p r)]

theorem beat {f g : ℕ → ℕ} (h : r < s)
    (a : (fun n => (f n:ℝ)) =Θ[atTop] fun n : ℕ => (n:ℝ)^r)
    (b : (fun n => (g n:ℝ)) =Θ[atTop] fun n : ℕ => (n:ℝ)^s) (c : ℕ) :
    ∀ᶠ n in atTop, c*f n < g n := by
  have q := (a.isBigO.trans_isLittleO (power_gap h)).trans_isBigO b.isBigO_symm
  obtain ⟨K,v⟩ := b.isBigO_symm.isBigOWith
  have p : (0:ℝ) < c+1 := by positivity
  filter_upwards [q.def (inv_pos.mpr p),v.bound,eventually_gt_atTop 0] with n z u hn
  have h₀ : (0:ℝ) < n := by positivity
  have m : 0 < (g n:ℝ) := by
    by_contra! bad
    rw [le_antisymm bad (Nat.cast_nonneg _),norm_zero,mul_zero] at u
    exact (norm_pos_iff.mpr (Real.rpow_pos_of_pos h₀ s).ne').not_ge u
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg m.le,
    ← div_eq_inv_mul,le_div_iff₀ p] at z
  have w : (c:ℝ)*f n < g n := by
    rcases (Nat.cast_nonneg (α := ℝ) (f n)).eq_or_lt with e|e
    · rwa [← e,mul_zero]
    linarith
  exact_mod_cast w

def Jump (k a b : ℕ) := ∀ c : ℕ, ∀ᶠ n in atTop,
  c * forcingNumber n k a < forcingNumber n k b ∧
  (c : ℕ∞) * minExtremalNumber n k a < minExtremalNumber n k b

theorem jump_of_orders (e : r < s) (i : a ≤ k.choose 2) (j : b ≤ k.choose 2)
    (u : Both k a r) (v : Both k b s) : Jump k a b := by
  intro c
  filter_upwards [beat e u.1 v.1 c,beat e u.2 v.2 c] with n h w
  obtain ⟨A,_,m⟩ := minimum n i
  obtain ⟨B,_,p⟩ := minimum n j
  rw [fixed,fixed,← m,← p,ENat.toNat_natCast,ENat.toNat_natCast] at w
  rw [← m,← p]
  exact ⟨h,by exact_mod_cast w⟩

#print axioms power_gap
#print axioms beat
#print axioms jump_of_orders
end Bounds766.Count
