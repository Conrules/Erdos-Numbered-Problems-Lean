import ErdosGraph3.LocalFlagSample

/-!
# Parameters for an incidence system of size comparable to N

For L with N ≤ 2^L, up to N(L+1)^3 positions are available,
while 4096q(L+1)^4 positions suffice to force a conflicting pair.
-/

noncomputable section
namespace Bounds667.Flags
open Finset SimpleGraph Real
open scoped Classical

namespace Board
variable {X : Type} [Fintype X] {q N L h j k m n u : ℕ} {A T U : Finset X} {x y z : X}

variable (B : Board X q N)

lemma fee (w : 0 < N) (b : N ≤ 2 * Fintype.card X) (L : ℕ) :
    3*(N*(L+1)^3)*(2*choices N L) < length q L * Fintype.card B.Flag := by
  have v : 1 ≤ N*(L+1) := Nat.mul_pos w (Nat.succ_pos _)
  have g : choices N L ≤ 131*N*(L+1) := by unfold choices;linarith only [v]
  have t : 0 < N^2*(L+1)^4 := by positivity
  calc
    _ ≤ 3 * (N*(L+1)^3)*(2*(131*N*(L+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ g)
    _ < 2048*N^2*(L+1)^4 := by linarith only [t]
    _ ≤ 4096*(L+1)^4*(Fintype.card X * N) := by
      linarith only [Nat.mul_le_mul_right (N*(L+1)^4) b]
    _ = _ := by rw [← B.flag_degree,length];ring

theorem choose_flags (w : N ≤ 2^L) (l : 0 < N) (b : N ≤ 2 * Fintype.card X)
    (n₀ : n ≤ N*(L+1)^3) :
    ∃ c : Fin n → B.Flag, ∀ T : Finset (Fin n), #T = length q L → ¬ B.compatible c T := by
  have g := B.base
  have h := (Nat.mul_le_mul_right (2*choices N L)
    (Nat.mul_le_mul_left 3 n₀)).trans_lt (B.fee l b L)
  have v : 0 < Fintype.card B.Flag := by
    by_contra! z
    rw [show Fintype.card B.Flag = 0 by omega,mul_zero] at h
    omega
  exact B.sample w v le_rfl (by unfold length; positivity) h

end Board

#print axioms Board.fee
#print axioms Board.choose_flags
end Bounds667.Flags
