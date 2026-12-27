import ErdosGraph3.LineWide
import ErdosGraph3.LineShortTable

/-!
# A single choice of parameters for every j from two onwards

The finite table covers j from two through six. Later choices
maximize L subject to the explicit block condition. The lower
bound multiplier_bound shows the growth rate of these choices.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

def numerator (j : ℕ) := if j < 7 then 1 else multiplier j
def denominator (j : ℕ) :=
  if j < 3 then 36 else if j = 3 then 15 else if j = 4 then 9 else if j = 5 then 6 else 5

theorem denominator_pos (j : ℕ) : 0 < denominator j := by
  unfold denominator
  split_ifs <;> decide

theorem multiplier_max {j L : ℕ} (fit : L*stride L ≤ j) : L ≤ multiplier j := by
  by_cases h : 1 ≤ L
  · exact Nat.le_findGreatest (P := fun t => t*stride t ≤ j)
      ((Nat.le_mul_of_pos_right L (stride_pos h)).trans fit) fit
  omega

theorem multiplier_bound (j : ℕ) : j / Nat.clog 2 (76*j) ≤ multiplier j := by
  let m := j/stride j
  have h : m ≤ j := Nat.div_le_self _ _
  have a : stride m ≤ stride j := Nat.clog_mono_right 2 (Nat.mul_le_mul_left 76 h)
  exact multiplier_max ((Nat.mul_le_mul_left m a).trans (Nat.div_mul_le_self j (stride j)))

theorem choose_wide {j : ℕ} (hj : 7 ≤ j) :
    1 ≤ multiplier j ∧ multiplier j * stride (multiplier j) ≤ j := by
  have base : 1*stride 1 ≤ j := le_trans (by decide : 1*stride 1 ≤ 7) hj
  exact ⟨multiplier_max base,Nat.findGreatest_spec (P := fun t => t*stride t ≤ j)
    (show 1 ≤ j by omega) base⟩

theorem numerator_pos (j : ℕ) : 0 < numerator j := by
  rw [numerator]
  split
  · decide
  exact (choose_wide (by omega)).1

theorem saving_all (j : ℕ) (hj : 2 ≤ j) : Saving j (numerator j) (denominator j) := by
  by_cases h : j < 7
  · have a : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases a with rfl|rfl|rfl|rfl|rfl
    · exact save_2
    · exact save_3
    · exact save_4
    · exact save_5
    exact save_6
  have z : 7 ≤ j := by omega
  obtain ⟨l,t⟩ := choose_wide z
  rw [numerator,if_neg h,denominator,if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega)]
  exact save_wide z l t

theorem multiplier_values :
    multiplier 7 = 1 ∧ multiplier 16 = 2 ∧ multiplier 24 = 3 ∧
    multiplier 36 = 4 ∧ multiplier 45 = 5 ∧ multiplier 80 = 8 := by decide
#print axioms multiplier_bound
#print axioms choose_wide
#print axioms saving_all
#print axioms multiplier_values
end Bounds934
