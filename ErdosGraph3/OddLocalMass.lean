import ErdosGraph3.OddLocal
import ErdosGraph3.OddParity

/-!
# Bounding the overlap of parity amplitudes

When there is no short odd cycle, one of the two amplitudes is
small at each coordinate. Multiplying by the squared amplitude
of its partner before summing avoids a factor of the order.
-/

namespace Bounds609
open Finset Sample SimpleGraph

private lemma pair_overlap {a b δ : ℝ} (hd : 0 ≤ δ)
    (h : b^2 ≤ δ ∨ a^2 ≤ δ) :
    (2*a*b)^2 ≤ 4*δ*(a^2+b^2) := by
  rcases h with h|h
  · nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg a),
      mul_nonneg hd (sq_nonneg b)]
  · nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg b),
      mul_nonneg hd (sq_nonneg a)]

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {L T : ℕ} {p : ℝ}

theorem overlap_mass (hp : 0 < p) (hp1 : p ≤ 1)
    (hno : ∀ v (c : G.Walk v v), c.IsCycle → Odd c.length → 2*T < c.length)
    (hL : 0 < L) (hδ : 2 * p^(2*T) * (L:ℝ)^2 ≤ 1/2048)
    (x : V) (ξ : V → Fin L) :
    (∑ z, overlap G p (inverse ξ) x z ^ 2) ≤
      ((∑ z, (Fv G p (inverse ξ) true x z ^ 2 + Fv G p (inverse ξ) false x z ^ 2))/32)^2 := by
  let a := fun z => Fv G p (inverse ξ) true x z ^ 2 + Fv G p (inverse ξ) false x z ^ 2
  let S := ∑ z, a z
  have ha (z : V) : 0 ≤ a z := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hs : 0 ≤ S := sum_nonneg fun z _ => ha z
  have hh : 1/(L:ℝ) ≤ amp (envelope G p x) ξ x :=
    div_le_div₀ (Real.sqrt_nonneg _) (envelope_self G p x) (den_pos _) (den_le _)
  have hlo : (1/(L:ℝ))^2 ≤ S := by
    refine (pow_le_pow_left₀ (by positivity) hh 2).trans ?_
    rw [← amp_energy]
    exact single_le_sum (f := a) (fun z _ => ha z) (mem_univ x)
  have he : 4*p^(2*T) ≤ S/1024 := by
    rw [div_pow, one_pow, div_le_iff₀ (by positivity)] at hlo
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < (L:ℝ)^2 by positivity)
    linarith
  have heach (z : V) : overlap G p (inverse ξ) x z ^ 2 ≤ 4*p^(2*T) * a z := by
    have hi : (inverse ξ z)^2 ≤ 1 :=
      pow_le_one₀ (div_nonneg zero_le_one (den_pos _).le) ((div_le_one (den_pos _)).mpr (one_le_den _))
    apply pair_overlap (by positivity)
    rw [Fv_sq,Fv_sq]
    exact (pw_small hp.le hp1 hno x z).imp
      (fun h => (mul_le_of_le_one_left (sq_nonneg _) hi).trans h)
      (fun h => (mul_le_of_le_one_left (sq_nonneg _) hi).trans h)
  refine (sum_le_sum fun z _ => heach z).trans ?_
  rw [← Finset.mul_sum]
  change 4 * p^(2*T) * S ≤ (S/32)^2
  linarith only [mul_le_mul_of_nonneg_right he hs]

#print axioms overlap_mass
end Bounds609
