import ErdosGraph3.LineAll

/-!
# Explicit specializations at diameters four through thirteen

Each pair of consecutive diameters shares one rational
coefficient. The numerator of the edge bound is rounded up
only after multiplying by d^t.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

theorem h_4_5 {t : ℕ} (ht : t = 4 ∨ t = 5) (d : ℕ) (hd : 0 < d) :
    h t d ≤ (6912*d^t+4608)/4609 := by
  have h : t/2 = 2 := by omega
  have s : Saving (t/2) 1 36 := h.symm ▸ save_2
  apply le_trans (h_certified (by omega) (by decide) s d hd)
  rw [limitEdges,h]
  omega

theorem h_6_7 {t : ℕ} (ht : t = 6 ∨ t = 7) (d : ℕ) (hd : 0 < d) :
    h t d ≤ (46080*d^t+30720)/30721 := by
  have h : t/2 = 3 := by omega
  have s : Saving (t/2) 1 15 := h.symm ▸ save_3
  apply le_trans (h_certified (by omega) (by decide) s d hd)
  rw [limitEdges,h]
  omega

theorem h_8_9 {t : ℕ} (ht : t = 8 ∨ t = 9) (d : ℕ) (hd : 0 < d) :
    h t d ≤ (442368*d^t+294912)/294913 := by
  have h : t/2 = 4 := by omega
  have s : Saving (t/2) 1 9 := h.symm ▸ save_4
  apply le_trans (h_certified (by omega) (by decide) s d hd)
  rw [limitEdges,h]
  omega

theorem h_10_11 {t : ℕ} (ht : t = 10 ∨ t = 11) (d : ℕ) (hd : 0 < d) :
    h t d ≤ (4718592*d^t+3145728)/3145729 := by
  have h : t/2 = 5 := by omega
  have s : Saving (t/2) 1 6 := h.symm ▸ save_5
  apply le_trans (h_certified (by omega) (by decide) s d hd)
  rw [limitEdges,h]
  omega

theorem h_12_13 {t : ℕ} (ht : t = 12 ∨ t = 13) (d : ℕ) (hd : 0 < d) :
    h t d ≤ (62914560*d^t+41943040)/41943041 := by
  have h : t/2 = 6 := by omega
  have s : Saving (t/2) 1 5 := h.symm ▸ save_6
  apply le_trans (h_certified (by omega) (by decide) s d hd)
  rw [limitEdges,h]
  omega

theorem denominator_le (j : ℕ) : denominator j ≤ 36 := by
  unfold denominator
  split_ifs <;> decide

theorem comparison_all {t : ℕ} (ht : 4 ≤ t) :
    ((50:ℝ)*numerator (t/2)/9)*(1/(400*4^(t-1))) ≤
      (2*numerator (t/2):ℝ)/(denominator (t/2)*16^(t/2)) :=
  saving_compare (by omega) (denominator_pos _) (denominator_le _)

#print axioms h_4_5
#print axioms h_6_7
#print axioms h_8_9
#print axioms h_10_11
#print axioms h_12_13
#print axioms comparison_all
end Bounds934
