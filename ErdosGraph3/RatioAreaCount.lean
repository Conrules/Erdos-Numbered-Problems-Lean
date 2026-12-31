import ErdosGraph3.RatioAreaBox

/-!
# A quantitative density of exceptional pairs

A bad maximum at radius k yields more than an (ε/4400)² share
of bad pairs in the square of side 22k at half the tolerance.
-/

noncomputable section
namespace Bounds627.Area
open Finset Real Filter RamseyGaps Bounds627 Bounds627.Pascal
open scoped Topology
open scoped Classical

variable {k m n i j a b d s t : ℕ} {r x y u v w ε : ℝ} {H : ℕ → ℝ}

lemma count_box (f : Regular H) (u : 13 ≤ k) (b : ε ≤ 1)
    (q : (d:ℝ) ≤ ε*k/200) (l : H k + ε*k < log (P k)) :
    (d+1)^2 ≤ #(errors H (ε/2) (22*k)) := by
  obtain ⟨s,t,h,e,w,v,a,c⟩ := window u
  rw [e] at l
  have j : d ≤ k := by
    rw [←Nat.cast_le (α := ℝ)]
    linarith only [q,mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) k),
      Nat.cast_nonneg (α := ℝ) k]
  have r : (Icc s (s+d)) ×ˢ (Icc t (t+d)) ⊆ errors H (ε/2) (22*k) := by
    rintro ⟨i,j'⟩ p
    obtain ⟨m,n⟩ := mem_product.mp p
    have g := spread f (by omega) b q h a c l m n
    rw [mem_Icc] at m n
    exact mem_errors.mpr ⟨by omega,by omega,g⟩
  have y := card_le_card r
  rwa [card_product,Nat.card_Icc,Nat.card_Icc,show s+d+1-s = d+1 by omega,
    show t+d+1-t = d+1 by omega,←pow_two] at y

theorem many (f : Regular H) (u : 13 ≤ k) (p : 0 < ε) (b : ε ≤ 1)
    (l : H k + ε*k < log (P k)) :
    (ε/4400)^2 < density H (ε/2) (22*k) := by
  let d := ⌊ε*k/200⌋₊
  have y := count_box f u b (Nat.floor_le (by positivity : 0 ≤ ε*k/200)) l
  have t : ε*k/200 < (d:ℝ)+1 := Nat.lt_floor_add_one _
  have v : 0 < k := by omega
  have g : ε/4400 * ((22*k:ℕ):ℝ) < ((d+1:ℕ):ℝ) := by
    push_cast
    linarith only [t]
  rw [density,lt_div_iff₀ (by positivity),←mul_pow]
  exact (pow_lt_pow_left₀ g (by positivity) (by decide : 2 ≠ 0)).trans_le
    (by exact_mod_cast y)
#print axioms count_box
#print axioms many
end Bounds627.Area
