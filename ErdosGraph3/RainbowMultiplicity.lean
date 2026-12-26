import ErdosGraph3.RainbowPairs
import ErdosGraph3.RainbowChoices

/-!
# Conditional supersaturation for a rainbow K(2,4) in eight colours

For d >= 47 and L(x,y) <= 2d, there are at least
  d² (1 + floor((d-47)/1024))^4 / 2
copies, counted by an ordered pair of poles and an unordered set
of four middle vertices. In particular the conclusion has order n^6
with n = 8d+1.
-/

noncomputable section
namespace Bounds811
open Finset
open scoped Classical
variable {A V : Type*} [Fintype V] [Fintype A] [Nonempty V] {c : V → V → A}
    {d k : ℕ}

def totalCopies (c : V → V → A) : ℕ := ∑ p : V × V, #(copiesAt c p.1 p.2)

theorem copies_lower (h : Balanced c d) (m : Fintype.card A = 8)
    (hd : 1024*k+47 ≤ d) (small : ∀ x y, x ≠ y → agreement c x y ≤ 2*d) :
    d^2*(k+1)^4 ≤ 2*totalCopies c := by
  let u := Fintype.card A^2*k
  have a := many_K24 (u := u) h m (by unfold u; rw [m]; omega) small
  have b : #(strongPairs c u)*(k+1)^4 ≤ totalCopies c := by
    calc
      _ = ∑ _p ∈ strongPairs c u, (k+1)^4 := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ p ∈ strongPairs c u, #(copiesAt c p.1 p.2) :=
        sum_le_sum fun _ hp => strong_count (mem_strong.mp hp) m
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
  calc
    _ ≤ 2*#(strongPairs c u)*(k+1)^4 := Nat.mul_le_mul_right _ a
    _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ b

theorem supersaturation_K24 (h : Balanced c d) (m : Fintype.card A = 8)
    (hd : 47 ≤ d) (small : ∀ x y, x ≠ y → agreement c x y ≤ 2*d) :
    d^2*((d-47)/1024+1)^4 ≤ 2*totalCopies c :=
  copies_lower h m (by omega) small

theorem sixth_power_K24 (h : Balanced c d) (m : Fintype.card A = 8)
    (hd : 47 ≤ d) (small : ∀ x y, x ≠ y → agreement c x y ≤ 2*d) :
    d^6 ≤ 2*1070^4*totalCopies c := by
  have b := supersaturation_K24 h m hd small
  have w : d ≤ 1070*((d-47)/1024+1) := by omega
  calc
    _ = d^2*d^4 := by ring
    _ ≤ d^2*(1070*((d-47)/1024+1))^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w 4)
    _ = 1070^4 * (d^2*((d-47)/1024+1)^4) := by ring
    _ ≤ 1070^4 * (2*totalCopies c) := Nat.mul_le_mul_left _ b
    _ = _ := by ring

#print axioms supersaturation_K24
#print axioms sixth_power_K24
end Bounds811
