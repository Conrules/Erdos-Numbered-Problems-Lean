import ErdosGraph3.RamseyDropsIncrement

/-!
# An exponent drop persists over a whole interval

If the exponent falls by more than ε from n to 3n then a drop
of more than ε/4 also occurs at nearby larger arguments.
-/

noncomputable section
namespace RamseyGaps.Drops
open Finset Real Filter RamseyGaps.Inverse RamseyGaps.Mesh
open scoped Topology
open scoped Classical

variable {i j k l m n a b d J K : ℕ} {x y u v w z r ε : ℝ}

def drop (ε : ℝ) (n : ℕ) := slope diag (3*n) + ε < slope diag n

lemma drop_iff (p : 0 < n) :
    drop ε n ↔ L (3*n) + 3*ε*n < 3*L n := by
  have w : 0 < (n:ℝ) := Nat.cast_pos.mpr p
  unfold drop Mesh.slope L
  rw [Nat.cast_mul,Nat.cast_ofNat]
  field_simp

theorem spread (p : 0 < n) (u : 0 < ε) (h : drop ε n)
    (v : n ≤ m) (r : m ≤ 2*n) (d : (m:ℝ)-n ≤ ε*n/8) :
    drop (ε/4) m := by
  have l := increment (show 0 < 3*n by omega) (Nat.mul_le_mul_left 3 v)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at l
  have q : (m:ℝ) ≤ 2*n := by exact_mod_cast r
  rw [drop_iff (p.trans_le v)]
  linarith only [l,d,(drop_iff p).mp h,monotone p v,mul_le_mul_of_nonneg_left q u.le]

def exceptions (ε : ℝ) (N : ℕ) :=
  (Icc 1 N).filter (drop ε)

def fraction (ε : ℝ) (N : ℕ) := (#(exceptions ε N):ℝ) / N
#print axioms drop_iff
#print axioms spread
end RamseyGaps.Drops
