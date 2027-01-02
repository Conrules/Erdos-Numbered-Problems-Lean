import ErdosGraph3.LocalFlagMoment

/-!
# Two exceptional sets from an incidence variance bound

The deviations are scaled by q, so all calculations are
integral. For a nonempty set T, very few rows can meet at
most |T|/(2q) or at least half of T.
-/

noncomputable section
namespace Bounds667.Flags
open Finset SimpleGraph Real
open scoped Classical

namespace Board
variable {X : Type} [Fintype X] {q N L h j k m n u : ℕ} {A T U : Finset X} {x y z : X}

variable (B : Board X q N)

def delta (T : Finset X) (x : X) : ℤ := (q:ℤ)*B.hit T x - #T

theorem variance (T : Finset X) :
    ∑ x, (B.delta T x)^2 ≤ (N:ℤ)*q*#T := by
  have f : (q:ℤ) * (∑ x, (B.hit T x:ℤ)) = #T * (N:ℤ) := by
    exact_mod_cast B.first T
  have g : (q:ℤ)^2 * (∑ x, (B.hit T x:ℤ)^2) ≤
      N * (#T:ℤ)^2 + (q:ℤ)*N*#T := by exact_mod_cast B.second T
  have s : (Fintype.card X:ℤ) ≤ N := by exact_mod_cast B.size
  simp only [delta,sub_sq,mul_pow,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
    sum_const,nsmul_eq_mul,card_univ]
  linarith only [f,g,mul_le_mul_of_nonneg_right s (sq_nonneg (#T:ℤ)),
    congrArg (fun z => z*(#T:ℤ)) f]

theorem restrict (A T : Finset X) : ∑ x ∈ A, (B.delta T x)^2 ≤ (N:ℤ)*q*#T :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans
    (B.variance T)

def poor (T : Finset X) := univ.filter (fun x => 2*q*B.hit T x ≤ #T)

def heavy (T : Finset X) := univ.filter (fun x => #T ≤ 2 * B.hit T x)

lemma poor_mem : x ∈ B.poor T ↔ 2*q*B.hit T x ≤ #T := by simp [poor]
lemma heavy_mem : x ∈ B.heavy T ↔ #T ≤ 2*B.hit T x := by simp [heavy]

theorem few_poor (T : Finset X) : #(B.poor T)*#T ≤ 4*N*q := by
  by_cases h : #T = 0
  · simp [h]
  have i : 0 < (#T:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have a (x : X) (u : x ∈ B.poor T) : (#T:ℤ)^2 ≤ 4*(B.delta T x)^2 := by
    have w : (2:ℤ)*q*B.hit T x ≤ #T := by exact_mod_cast (B.poor_mem.mp u)
    have v : (#T:ℤ) ≤ -2*B.delta T x := by unfold delta;linarith only [w]
    linarith only [pow_le_pow_left₀ i.le v 2]
  have z := sum_le_sum a
  rw [sum_const,nsmul_eq_mul,← mul_sum] at z
  have u : (#(B.poor T):ℤ)*#T ≤ 4*N*q := by
    apply le_of_mul_le_mul_right _ i
    linarith only [z,B.restrict (B.poor T) T]
  exact_mod_cast u

theorem few_heavy (T : Finset X) : q * #T * #(B.heavy T) ≤ 16*N := by
  by_cases h : #T = 0
  · simp [h]
  have i : 0 < (#T:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have l : (4:ℤ) ≤ q := by exact_mod_cast B.base
  have a (x : X) (u : x ∈ B.heavy T) :
      ((q:ℤ)*#T)^2 ≤ 16*(B.delta T x)^2 := by
    have w : (#T:ℤ) ≤ 2*B.hit T x := by exact_mod_cast B.heavy_mem.mp u
    have v : (q:ℤ)*#T ≤ 4*B.delta T x := by
      unfold delta
      nlinarith only [w,i,l]
    linarith only [pow_le_pow_left₀ (by positivity) v 2]
  have z := sum_le_sum a
  rw [sum_const,nsmul_eq_mul,← mul_sum] at z
  have u : (q:ℤ)*#T*#(B.heavy T) ≤ 16*N := by
    apply le_of_mul_le_mul_right _ (show 0 < (q:ℤ)*#T by positivity)
    linarith only [z,B.restrict (B.heavy T) T]
  exact_mod_cast u

end Board

#print axioms Board.variance
#print axioms Board.few_poor
#print axioms Board.few_heavy
end Bounds667.Flags
