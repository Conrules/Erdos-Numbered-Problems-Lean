import ErdosGraph3.OddMixedFrame
import ErdosGraph3.OddSharpEnergy
import ErdosGraph3.OddSharpDecay

/-!
# An adjustable odd-cycle bound above the binary threshold

Use `a` extra bits of precision in the reciprocal denominator.
The constraint on `d` is numerical. No graph parameters other
than the number of colours occur in it.
-/

namespace Bounds609.Sharp
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

theorem parametric [Nonempty V] (hk : 12 ≤ k) (hN : Fintype.card V = 2^k+1)
    (G : Fin k → SimpleGraph V)
    (cover : ∀ x y, x ≠ y → ∃ i, (G i).Adj x y)
    (a : ℕ) (d : ℝ) (hd : 10 ≤ d)
    (hc : 3*57600/57599 * cost a ≤ d)
    {T : ℕ} (ht : 0.6932 * (d*k) * ((k:ℝ)+a+6) ≤ T) :
    ∃ i v, ∃ c : (G i).Walk v v, c.IsCycle ∧ Odd c.length ∧ c.length ≤ 2*T := by
  by_contra hc'
  let L := 2^a * Fintype.card V
  have hl : 0 < L := by unfold L; rw [hN]; positivity
  have hno (i : Fin k) (v : V) (c : (G i).Walk v v) (a : c.IsCycle) (b : Odd c.length) :
      2*T < c.length := lt_of_not_ge fun d => hc' ⟨i,v,c,a,b,d⟩
  have hD : 120 ≤ d*(k:ℝ) := by
    have hk' : (12:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  let p := ratio (d*k)
  obtain ⟨hp,hp1⟩ : 0 < p ∧ p ≤ 1 := ratio_bounds hD
  have hδ := ratio_tail (N := Fintype.card V) (L := L) (a := a) hk hN rfl hD ht
  let μ := fun i => envelope (G i) p
  obtain ⟨ξ,hξ⟩ := select_denominators (a := a) (L := L) hk hN rfl μ
    (fun _ _ _ => Real.sqrt_nonneg _) (fun i x => zero_lt_one.trans_le (envelope_self _ _ _))
  let w := fun i => Bounds609.inverse (ξ i)
  have hrow (i : Fin k) (x : V) : 0 < nn G p w i x ∧
      (799/800) * burden G p w i x ≤ 4/3 * score (μ i x) (ξ i) + 3/4 := by
    exact energy_bound hp hp1 (hno i) hl hδ x (ξ i) (Real.sqrt_nonneg _)
      (Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _))
  have hn : 0 ≤ (1-p^2)/p := div_nonneg (by nlinarith) hp.le
  have kpos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have dpos : 0 < d := by linarith
  have hcost (x : V) : (1-p^2)/p * (∑ i, burden G p w i x) ≤ 2/3 := by
    have H := sum_le_sum (s := univ) fun i _ => (hrow i x).2
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at H
    have he : (∑ i, burden G p w i x) ≤ cost a*k := by
      unfold cost
      linarith only [H,hξ x]
    refine (mul_le_mul_of_nonneg_left he hn).trans ?_
    have hs : 0 ≤ cost a * k := by unfold cost loss; positivity
    refine (mul_le_mul_of_nonneg_right (ratio_beta hD) hs).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hc kpos.le]
  have h := mixed_frame G cover hp hn (fun i x => (hrow i x).1)
    (fun i x => overlap_mass hp hp1 (hno i) hl hδ x (ξ i)) hcost
  omega

#print axioms parametric
end Bounds609.Sharp
