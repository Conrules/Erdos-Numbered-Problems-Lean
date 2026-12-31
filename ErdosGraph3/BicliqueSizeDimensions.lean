import ErdosGraph3.BicliqueSizeTransfer

/-!
# An integral complete bipartite witness

Use the integer immediately above the real threshold on the large side.
-/

noncomputable section
namespace Bounds560
open Finset SimpleGraph Real Bounds560.Matrix Bounds567.Packing
open scoped Classical

variable {V W Z : Type} {G F : SimpleGraph V} {X : Finset W} {Y : Finset Z}
  {m n k a b : ℕ} {r t : ℝ} {A : W → Z → Prop}

def reach (n : ℕ) := 2^n * exp 1 * intercept (√(√(n:ℝ)))

def columns (n : ℕ) := ⌊reach n⌋₊+1

lemma roots (h : 4096 ≤ n) : 8 ≤ √(√(n:ℝ)) ∧ (√(√(n:ℝ)))^4 = (n:ℝ) := by
  constructor
  · rw [le_sqrt (by norm_num) (by positivity),le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast show (8^2)^2 ≤ n from h
  rw [show 4 = 2*2 by rfl,pow_mul,sq_sqrt (by positivity),sq_sqrt (by positivity)]

lemma reach_pos (h : 4096 ≤ n) : 0 < reach n := by
  have j := (roots h).1
  have w : 0 < intercept (√(√(n:ℝ))) := by
    have l := (Rows.scale j).1
    unfold intercept
    unfold Rows.level at l
    linarith only [j,l]
  unfold reach
  positivity

theorem witness (h : 4096 ≤ n) : arrows (host (2*halfSide n) (columns n)) n n := by
  obtain ⟨j,q⟩ := roots h
  apply host_arrows
  intro A
  refine Matrix.square A h (by simp) j q ?_
  rw [card_univ,Fintype.card_fin,columns,Nat.cast_add,Nat.cast_one]
  exact Nat.lt_floor_add_one (reach n)

theorem exact_upper (h : 4096 ≤ n) : size n ≤ 2*halfSide n * columns n :=
  size_le (witness h)
#print axioms roots
#print axioms reach_pos
#print axioms witness
#print axioms exact_upper
end Bounds560
