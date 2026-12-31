import ErdosGraph3.ShadowUniformCount
import ErdosGraph3.ShadowUniformPrune
import ErdosGraph3.ShadowEnergyBound

/-!
# Four edges in arbitrary uniformity: an improved quadratic upper bound

For fixed r = h+2, a simple r-graph with no four edges
on at most 4r−5 vertices has at most
(1/(2r(r−1)(r−2)) + o(1)) n² edges. This improves the
four-edge coefficient 2/(r²(2r−3)) for linear families
from Gishboliner and Solymosi, arXiv:2606.25931, when r ≥ 4.
The case r = 3 is treated more sharply in ShadowUpper.
-/

noncomputable section
namespace Bounds1178.Blocks
open Finset SimpleGraph Bounds810 Filter
open scoped Classical

variable {V : Type*} {H F : Finset (Finset V)} {h n : ℕ}
  {e f g j D : Finset V} {i x y z u v w : V} {ε : ℝ}

def volume (h : ℕ) := ((h:ℝ)+2)*(h+1)

def coefficient (h : ℕ) : ℝ := 1 / (2*((h:ℝ)+2)*(h+1)*h)

lemma volume_one (h : ℕ) : 1 ≤ volume h := by
  unfold volume
  linarith only [sq_nonneg (h:ℝ),Nat.cast_nonneg h (α := ℝ)]

lemma volume_pos (h : ℕ) : 0 < volume h := by unfold volume; positivity

lemma normalize (p : 1 ≤ h) :
    volume h * coefficient h = Energy.rate h := by
  have t : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h from p)
  unfold volume coefficient Energy.rate
  rw [Nat.cast_one]
  rw [← mul_div_assoc,mul_one,div_eq_div_iff (by positivity) (by positivity)]
  ring

lemma linear_of_bound (p : 1 ≤ h) (e : 0 < ε)
    {H : Finset (Finset (Fin n))} (a : Free H h) (k : Linear H h)
    (u : weight (graph H).Adj univ univ ≤ (Energy.rate h+ε)*(n:ℝ)^2) :
    (#H:ℝ) ≤ (coefficient h+ε)*(n:ℝ)^2 := by
  rw [weight_eq a.shape k,← normalize p] at u
  apply (mul_le_mul_iff_right₀ (volume_pos h)).mp
  refine u.trans ?_
  rw [← mul_assoc,mul_add]
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (le_mul_of_one_le_left e.le (volume_one h))) (sq_nonneg _)

lemma remove_cost [Fintype V] (a : Free H h) :
    ∃ F ⊆ H, Linear F h ∧ (#H:ℝ) ≤ #F + Fintype.card V := by
  obtain ⟨F,s,k,t⟩ := linearize a
  have u : #H ≤ #F + Fintype.card V := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < h+3 by omega)
    linarith only [t,Nat.zero_le (h*Fintype.card V),Nat.zero_le (Fintype.card V)]
  exact ⟨F,s,k,by exact_mod_cast u⟩

theorem density (p : 1 ≤ h) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)),
      Free H h → (#H:ℝ) ≤ (coefficient h + ε)*(n:ℝ)^2 := by
  have q : 0 < ε/2 := by positivity
  obtain ⟨N,t⟩ := exists_nat_gt (1 / (ε/2))
  filter_upwards [Energy.shadow_bound p q,eventually_ge_atTop N] with n r m
  intro H a
  obtain ⟨F,s,k,c⟩ := remove_cost a
  rw [Fintype.card_fin] at c
  have u := linear_of_bound p q (a.mono s) k (r _ _ (system (a.mono s) k))
  have v := (div_le_iff₀ q).mp (t.le.trans (Nat.cast_le.mpr m))
  linarith only [c,u,mul_le_mul_of_nonneg_left v (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

#print axioms normalize
#print axioms linear_of_bound
#print axioms remove_cost
#print axioms density
end Bounds1178.Blocks
