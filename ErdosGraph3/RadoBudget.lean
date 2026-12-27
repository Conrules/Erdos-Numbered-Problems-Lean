import ErdosGraph3.RadoPairRatio
import ErdosGraph3.RadoCriterion

/-!
# A tournament recursion with a freely chosen local bound

Allow distinct leading and error coefficients and any positive
scale. The same parameters apply to every step of the induction.
The criterion is finite, including its rounding at integer orders.
-/

noncomputable section
namespace Bounds112

namespace Avoid
open Finset HardCore Real
open scoped Classical
variable {V : Type} {G : V → V → Prop} {S : Finset V} {k m : ℕ}
  {D L P c e y : ℝ}

theorem priced_step (h : Avoid G k (m+1) S)
    (bound : ∀ R, Avoid G k m R → (#R : ℝ) ≤ P ∧ Sparse G R D)
    (hp : 0 ≤ P) (hd : 0 ≤ D) (hl : 0 < L) (hy : 1 ≤ y)
    (hc : 0 ≤ c) (he : 0 ≤ e) (price : Price c e) :
    (1+log y)*((#S : ℝ)-k) ≤ k * (y*L*(1+D) + (c+e/L)*P) := by
  have deg := h.degree_bound (fun R a => (bound R a).1)
  let t := 1 / ((1+D)*L)
  have py : 0 < y := by linarith
  have ly := log_nonneg hy
  have ht : 0 < t := by unfold t; positivity
  have hu : (1+D)*t = 1/L := by
    unfold t
    field_simp
  have b : 0 ≤ (c+e*(1/L))/2 := by positivity
  have a : 0 ≤ 1+log y+y/t+2*P*((c+e*(1/L))/2) := by positivity
  have o := deg.order (c := 1+log y) ht b a h.cap (by
    intro x hx R r
    obtain ⟨A,B,eq,d,ar,br⟩ := h.split hx r
    rw [← eq]
    exact price.test (bound A ar).2 (bound B br).2 d hd ht hu py)
  have v : y/t = y*L*(1+D) := by
    unfold t
    field_simp
  rw [v,show e*(1/L) = e/L by ring] at o
  linarith only [o]

end Avoid
open Finset HardCore Real

structure PricedTest (n B L y c e : ℝ) : Prop where
  base : 1 ≤ B
  scale : 0 < L
  point : 1 ≤ y
  constant : 0 ≤ c
  error : 0 ≤ e
  price : Price c e
  step : y*L*(1+2*n/B) + (c+e/L)*n ≤ (1+log y)*(B-1)

namespace PricedTest
variable {V : Type} {G : V → V → Prop} {S : Finset V} {k : ℕ}
  {n B L y c e P v : ℝ}

theorem grow (h : PricedTest n B L y c e) (hk : (k : ℝ) ≤ n) (hp : (k : ℝ) ≤ P)
    (o : (1+log y)*(v-k) ≤ k * (y*L*(1+2*P/B) + (c+e/L)*P)) :
    v ≤ P * B := by
  have bn := h.base
  have lp := h.scale
  have py := h.point
  have cs := h.constant
  have es := h.error
  have pn := (Nat.cast_nonneg k).trans hp
  have ly := log_nonneg py
  have r := mul_le_mul_of_nonneg_left h.step pn
  have a := mul_le_mul_of_nonneg_right hp (show 0 ≤ y*L by positivity)
  have b := mul_le_mul_of_nonneg_right hk (show 0 ≤ y*L*(2*P/B) by positivity)
  have mulP := mul_le_mul_of_nonneg_right hk (show 0 ≤ (c+e/L)*P by positivity)
  simp only [div_eq_mul_inv] at o r b mulP
  apply le_of_mul_le_mul_left _ (show 0 < 1+log y by positivity)
  linarith only [o,r,a,b,mulP,mul_le_mul_of_nonneg_left hp (show 0 ≤ 1+log y by positivity)]

theorem power (h : PricedTest n B L y c e) (hk : (k : ℝ) ≤ n) (j : ℕ) :
    ∀ S : Finset V, Avoid G k (j+2) S →
      (#S : ℝ) ≤ k * B^j ∧ Sparse G S (2*(k*B^j)/B) := by
  have hb := h.base
  have bp : 0 < B := by linarith
  induction j with
  | zero =>
    intro S a
    refine ⟨?_,a.base_degree (by positivity)⟩
    rw [pow_zero,mul_one]
    exact Nat.cast_le.mpr (a.cap S (Subset.refl _) a.base)
  | succ j ih =>
    intro S a
    have p : (k : ℝ) ≤ k * B^j :=
      le_mul_of_one_le_right (Nat.cast_nonneg k) (one_le_pow₀ hb)
    have d : Sparse G S (2*(k*B^j)) := a.degree_bound (fun R r => (ih R r).1)
    have o := a.priced_step ih (by positivity) (by positivity) h.scale h.point h.constant h.error h.price
    rw [pow_succ,← mul_assoc (k : ℝ),← mul_assoc (2 : ℝ),mul_div_cancel_right₀ _ bp.ne']
    exact ⟨h.grow hk p o,d⟩

end PricedTest

#print axioms PricedTest.grow
#print axioms PricedTest.power

theorem erdos112_budget {n : ℕ} {B L y c e : ℝ}
    (hn : 1 ≤ n) (h : PricedTest n B L y c e) (j : ℕ) :
    (directed n (j+2) : ℝ) ≤ n * B^j := by
  obtain _|k := n
  · omega
  have b := h.base
  let N := ⌊((k+1 : ℕ) : ℝ)*B^j⌋₊
  have a : property (k+1) (j+2) N := by
    by_contra no
    obtain ⟨G,g⟩ := avoid_failure no
    have hi := (h.power (show (k : ℝ) ≤ ((k+1 : ℕ) : ℝ) by simp) j _ g).1
    rw [card_univ,Fintype.card_fin] at hi
    have le : ((k+1 : ℕ) : ℝ)*B^j < (N : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [Nat.cast_succ] at le
    linarith only [hi,le,one_le_pow₀ (n := j) b]
  have e : directed (k+1) (j+2) ≤ N := csInf_le' a
  exact (Nat.cast_le.mpr e).trans (Nat.floor_le (by positivity))

#print axioms erdos112_budget
end Bounds112
