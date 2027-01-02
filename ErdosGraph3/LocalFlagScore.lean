import ErdosGraph3.LocalFlagState

/-!
# A dyadic potential for finite incidence systems

Each row contributes the number of dyadic thresholds it has
reached above a given level. When a row is more than halved,
at least one contribution disappears at every relevant level.
-/

noncomputable section
namespace Bounds667.Flags
open Finset SimpleGraph Real
open scoped Classical

variable {j m n L : ℕ}

/-- Number of dyadic thresholds at or above j reached by n. -/
def score (j n : ℕ) := if 2^j ≤ n then Nat.log 2 n + 1 - j else 0

lemma score_mono (j : ℕ) (a : m ≤ n) : score j m ≤ score j n := by
  have w := Nat.log_mono_right (b := 2) a
  unfold score
  split_ifs <;> omega

lemma score_drop (a : 2^j ≤ n) (d : 2*m < n) : score j m < score j n := by
  have b := Nat.le_log_of_pow_le (by decide) a
  rw [score,score,if_pos a]
  split
  · rename_i u
    have s := (show 0 < 2^j by positivity).trans_le u
    have e := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^(Nat.log 2 m+1) ≤ n by
      rw [pow_succ]
      have t := Nat.pow_log_le_self 2 s.ne'
      omega)
    omega
  omega

lemma score_bound (j : ℕ) (a : n ≤ 2^L) : score j n ≤ L+1 := by
  have w := Nat.log_mono_right (b := 2) a
  rw [Nat.log_pow (by decide : 1 < 2)] at w
  unfold score
  split <;> omega

variable {X : Type} [Fintype X] {S T : State X}

def remain (S : State X) (j : ℕ) := ∑ y, score j #(S y)

lemma remain_mono (a : S ≤ T) (j : ℕ) : remain S j ≤ remain T j :=
  sum_le_sum fun y _ => score_mono j (card_le_card (a y))

theorem remain_bound (S : State X) (j : ℕ) (w : Fintype.card X ≤ 2^L) :
    remain S j ≤ #(level S j) * (L+1) := by
  have h (y : X) : score j #(S y) ≤ if 2^j ≤ #(S y) then L+1 else 0 := by
    split
    · exact score_bound j ((card_le_univ _).trans w)
    · rename_i t; simp [score,t]
  have t := sum_le_sum (s := univ) fun y _ => h y
  rw [← sum_filter,sum_const,smul_eq_mul] at t
  exact t

lemma remain_drop (a : S ≤ T) {A : Finset X} (b : A ⊆ level T j)
    (d : ∀ y ∈ A, 2*#(S y) < #(T y)) :
    remain S j + #A ≤ remain T j := by
  have h (y : X) : score j #(S y) + (if y ∈ A then 1 else 0) ≤ score j #(T y) := by
    split
    · rename_i t; exact score_drop (level_mem.mp (b t)) (d y t)
    · exact score_mono j (card_le_card (a y))
  have t := sum_le_sum (s := univ) fun y _ => h y
  have w : univ.filter (· ∈ A) = A := by ext; simp
  rw [sum_add_distrib,← sum_filter,w,sum_const,smul_eq_mul,mul_one] at t
  exact t

#print axioms score_drop
#print axioms remain_mono
#print axioms remain_bound
#print axioms remain_drop
end Bounds667.Flags
