import ErdosGraph3.PackEmbed

/-!
# A finite logarithmic degeneracy range

Here X bounds the ambient order and 8/p bounds the red degree divided by
the host order. The factor r is a reserve for the maximum point weight.
The theorem gains log r over the elementary degeneracy threshold.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type*} {B : Finset V} {G : SimpleGraph V} {H : SimpleGraph W}
  {n D J M a : ℝ} {d t : ℕ} {P : Law B} {T R : Finset W}
  {x y : W} {f : W → V} {w : W → V → ℝ}

structure Range (X p r : ℝ) (d : ℕ) : Prop where
  large : 2 ≤ X
  reserve : 64 ≤ r
  density : 128*r^2 ≤ p
  entropy : 24*log X ≤ r
  target : 64*d ≤ p*log r

variable {X p r : ℝ}

lemma Range.rp (h : Range X p r d) : 0 < r := by linarith [h.reserve]
lemma Range.pp (h : Range X p r d) : 0 < p := by
  linarith [h.density,pow_pos h.rp 2]

lemma Range.ap (h : Range X p r d) : 1 ≤ 24*log X := by
  have xp : 0 < X := by linarith [h.large]
  have b := log_le_sub_one_of_pos (inv_pos.mpr xp)
  rw [log_inv] at b
  have u : X⁻¹ ≤ (2:ℝ)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) h.large
  linarith

lemma Range.room (h : Range X p r d) (host : Host G B n D J)
    (upper : n ≤ X) (maxdeg : p*D ≤ 8*n) (walks : p*r^5*J ≤ n)
    (space : 4*(t:ℝ)*r ≤ n) : Room n D J r (24*log X) d t := by
  have dp := host.dp
  have np := host.pos
  have jp := host.jp
  have rp := h.rp
  have xp := np.trans_le upper
  have one : 1 ≤ r := by linarith [h.reserve]
  have slope := h.ap
  have ap : 0 < 24*log X := by linarith
  refine ⟨one,slope,?_,space,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right h.entropy (mul_pos rp dp).le,
      mul_le_mul_of_nonneg_right h.density dp.le,maxdeg]
  · rw [← Real.le_log_iff_exp_le rp]
    rw [div_mul_eq_mul_div,div_le_iff₀ np]
    linarith only [mul_le_mul_of_nonneg_left h.target dp.le,
      mul_le_mul_of_nonneg_right maxdeg (log_nonneg one)]
  · have e : 64*(d:ℝ) ≤ p*r :=
      h.target.trans (mul_le_mul_of_nonneg_left
        (by linarith [log_le_sub_one_of_pos rp]) h.pp.le)
    calc
      _ = (64*(d:ℝ))*(24*log X)*r^3*J := by ring
      _ ≤ (p*r)*r*r^3*J := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul e h.entropy ap.le (mul_pos h.pp rp).le)
          (by positivity)) jp.le
      _ = p*r^5*J := by ring
      _ ≤ _ := walks
  · have tx : (t:ℝ) ≤ X := by
      have u := mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (α := ℝ) t)
      linarith [Nat.cast_nonneg (α := ℝ) t]
    have z : n+1 ≤ X^2 := by nlinarith [h.large]
    rw [show 24*log X/8 = log (X^3) by rw [Real.log_pow]; norm_num; ring,
      Real.exp_log (pow_pos xp 3)]
    exact (mul_le_mul tx z (by positivity) xp.le).trans_eq (by ring)

theorem pack_range (h : Range X p r d) (host : Host G B n D J)
    (upper : n ≤ X) (maxdeg : p*D ≤ 8*n) (walks : p*r^5*J ≤ n)
    (space : 4*(#T:ℝ)*r ≤ n) (low : Degenerate H T d) : Fits H G T B :=
  pack host (h.room host upper maxdeg walks space) low le_rfl

#print axioms Range.room
#print axioms pack_range
end Bounds567.Packing
