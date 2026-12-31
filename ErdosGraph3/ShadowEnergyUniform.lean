import ErdosGraph3.ShadowEnergyFinite

/-!
# A uniform row bound from a constant test

The same threshold controls all row sets and all real
column coefficients. A constant coefficient then bounds
the total shadow degree on any row set.
-/

noncomputable section
namespace Bounds1178.Energy
open Finset SimpleGraph Bounds810 Filter
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {B : V → V → Finset V}
  {h κ : ℕ} {i x y z : V} {A S T C : Finset V}
  {u v w : V → ℝ} {r ε δ ρ L : ℝ}

lemma constant_score (G : SimpleGraph V) (h : ℕ) (A : Finset V) :
    ∑ x ∈ A, score G h 1 (fun _ => rate h 1) x =
      rate h 1 * (weight G.Adj A univ - rate h 1 * mass A * order V) := by
  rw [weight_sum]
  simp only [show 2 * rate h 1 - rate h 1 = rate h 1 by ring,score,entry,degreeIn,
    sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,← mul_sum]
  unfold mass order
  ring

lemma Uniform.linear (q : Uniform G h 1 ρ L) (p : 1 ≤ h) (A : Finset V) :
    weight G.Adj A univ ≤ rate h 1 * mass A * order V +
      2*h*(ρ*order V*mass A + L) := by
  have a := q A (fun _ => rate h 1)
  rw [constant_score] at a
  have d := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg h : (0:ℝ) ≤ h)
  rw [← mul_assoc,rate_mul p,Nat.cast_one] at d
  linarith only [d]

lemma Uniform.small (q : Uniform G h κ ρ (δ*(order V)^2)) (p : 0 ≤ ρ) :
    Uniform G h κ 0 ((ρ+δ)*(order V)^2) := by
  intro A v
  apply (q A v).trans
  have t := mul_le_mul_of_nonneg_left (mass_le A) (mul_nonneg p (order_nn V))
  linarith only [t]

theorem choose_size (h κ : ℕ) (p : 1 ≤ h) (e : 0 < ε) :
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (B : V → V → Finset V),
      N ≤ Fintype.card V → System G B h κ → Uniform G h κ 0 (ε*(order V)^2) := by
  have hp : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h from p)
  let r := ε/2 / (4*(h:ℝ))
  have a : 0 < r := by unfold r; positivity
  obtain ⟨N,s⟩ := exists_nat_gt (threshold r (length (r^4)) (ε/2))
  refine ⟨N,?_⟩
  intro V _ G B t b
  have u := finite b p a (show 0 < ε/2 by positivity) (s.le.trans (Nat.cast_le.mpr t))
  have f := u.small (by positivity)
  rw [show 4*(h:ℝ)*r + ε/2 = ε by
    unfold r
    rw [mul_div_cancel₀ _ (by positivity)]
    ring] at f
  exact f

#print axioms constant_score
#print axioms Uniform.linear
#print axioms choose_size
end Bounds1178.Energy
