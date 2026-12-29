import ErdosGraph3.PiecesFivePrice

/-!
# The two uses of the sixth-power estimate

With many partners the smaller core fits on a blue clique.
With few partners, use the moment bound inside the red
neighbourhood to embed the entire retained target greedily.
-/

noncomputable section
namespace Bounds568.Five
open Finset SimpleGraph Real Bounds567
open Bounds567.Packing Bounds567.Packing.Rare
open scoped Classical

variable {N c m F D t d : ℕ} {β X p M f : ℝ}

lemma inner_size (fp : 0 < F) (mom : F*D^2 ≤ 24*N)
    (vol : t*F ≤ 48*m*D)
    (price : 65536*(c:ℝ)*m^2*N ≤ β*(F:ℝ)^3) :
    (c:ℝ)*t^2 ≤ β := by
  have a : t^2*F^3 ≤ 65536*m^2*N := by
    linarith only [Nat.mul_le_mul_right F (Nat.pow_le_pow_left vol 2),
      Nat.mul_le_mul_left (m^2) mom,Nat.zero_le (m^2*N)]
  have b : (t:ℝ)^2*F^3 ≤ 65536*(m:ℝ)^2*N := by exact_mod_cast a
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (F:ℝ)^3)
  linarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg c),price]

lemma wide (cp : 0 < c) (np : 0 < N) (six : 2^27*c*m^3*N ≤ F^6) :
    72*m ≤ F^2 := by
  apply root_order (by decide : 0 < 3)
  have u : 1 ≤ c*N := Nat.mul_pos cp np
  linarith only [six,Nat.mul_le_mul_right (m^3) u,Nat.zero_le (m^3)]

lemma few_limit (fp : 0 < F) (square : d^2 ≤ 2*m) (big : 72*m ≤ F^2)
    (price : 2048*(m:ℝ)*β ≤ (F:ℝ)^3)
    (cap : (F:ℝ)*D^2 ≤ 32*β+2*F) : 3*d*D ≤ F := by
  have a : (d:ℝ)^2 ≤ 2*m := by exact_mod_cast square
  have b : 72*(m:ℝ) ≤ (F:ℝ)^2 := by exact_mod_cast big
  have p : 0 < (F:ℝ) := by exact_mod_cast fp
  have z : 3*(d:ℝ)*D ≤ F := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) p.le
    apply le_of_mul_le_mul_right _ p
    linarith only [price,mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ (D:ℝ)^2*F),
      mul_le_mul_of_nonneg_right b p.le,pow_pos p 3]
  exact_mod_cast z

#print axioms inner_size
#print axioms wide
#print axioms few_limit
end Bounds568.Five
